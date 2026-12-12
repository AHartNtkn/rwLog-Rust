import RwLogVerified.GraphLowering
import RwLogVerified.NativeValidationEntry
import RwLogVerified.GraphStack
import RwLog.Trusted.Syntax
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2

/-! Refinement of the native owned traversal of scoped source terms. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph RwLog

namespace RwLogVerified.GraphTermLowering

open GraphStack
abbrev Job := lowering.TermJob
abbrev RawTerm := source.SourceTerm

/-- Decode surface patterns under the completed local slot assignment. -/
def sourcePattern (slot : Usize → Nat) : RawTerm → Pat
  | .Var key => .var (slot key)
  | .Sym symbol => .sym symbol
  | .App function argument => .app (sourcePattern slot function) (sourcePattern slot argument)

/-- Variable visits in the order used to allocate span-local slots. -/
def sourceKeys : RawTerm → List Usize
  | .Var key => [key]
  | .Sym _ => []
  | .App function argument => sourceKeys function ++ sourceKeys argument

def jobKeys : Job → List Usize
  | .Visit term => sourceKeys term
  | .App => []

private abbrev keys (jobs : List Job) : List Usize := jobs.flatMap jobKeys

theorem source_pattern_rename (raw : RawTerm) (slotMap : Nat → Nat) :
    sourcePattern (fun key => slotMap key.val) raw =
      (sourcePattern (fun key => key.val) raw).rename slotMap := by
  induction raw with
  | Var key => rfl
  | Sym symbol => rfl
  | App _ _ first second => simp [sourcePattern, Term.rename, first, second]

theorem source_keys_correct (raw : RawTerm) :
    (sourceKeys raw).map (fun key => key.val) = (sourcePattern (fun key => key.val) raw).vars := by
  induction raw with
  | Var key => rfl
  | Sym symbol => rfl
  | App _ _ first second => simp [sourceKeys, sourcePattern, Term.vars, first, second]

/-- A slot allocated on the current visit agrees with the completed first-occurrence map. -/
theorem local_slot_matches_full (seen later : List Nat) (key size : Nat) (hit : Option Nat)
    (sizeEq : size = seen.eraseDups.length)
    (lookup : hit = if key ∈ seen then some (seen.eraseDups.idxOf key) else none) :
    hit.getD size = (seen ++ key :: later).eraseDups.idxOf key := by
  have present : key ∈ (seen ++ [key]).eraseDups := List.mem_eraseDups.mpr (by simp)
  rw [show seen ++ key :: later = (seen ++ [key]) ++ later by simp, List.eraseDups_append,
    List.idxOf_append_of_mem present, (GraphLowering.local_slot_first_occurrence seen key).2.1, lookup]
  split <;> rename_i existing
  · rfl
  · simpa [sizeEq] using (List.idxOf_eq_length (fun h => existing (List.mem_eraseDups.mp h))).symm

/-- Bound traversal work and storage writes, including room to borrow the UTF-8 spelling. -/
def sourceWork : RawTerm → Nat
  | .Var _ => 2
  | .Sym sym => (NativeValidationEntry.nameBytes sym).length + 2
  | .App function argument => sourceWork function + sourceWork argument + 2

def jobWork : Job → Nat
  | .Visit term => sourceWork term
  | .App => 1

private theorem source_work_positive (source : RawTerm) : 0 < sourceWork source := by
  cases source <;> simp [sourceWork]

private theorem job_work_positive (job : Job) : 0 < jobWork job := by
  cases job with
  | Visit term => exact source_work_positive term
  | App => decide

private abbrev work (jobs : List Job) : Nat := (jobs.map jobWork).sum

def stackWork (stack : Stack Job) : Nat :=
  (stack.slots.val.map (fun cell => cell.elim 0 jobWork)).sum

private theorem stack_work_eq {stack : Stack Job} {jobs : List Job} (known : StackAt stack jobs) :
    stackWork stack = work jobs := by
  obtain ⟨_, spare, slots⟩ := known
  unfold stackWork
  rw [slots]
  simp [List.map_map, Function.comp_def, List.map_reverse]

private theorem stack_count_le_work (jobs : List Job) : jobs.length ≤ work jobs := by
  induction jobs with
  | nil => decide
  | cons head tail ih =>
    have h := job_work_positive head
    change tail.length + 1 ≤ jobWork head + work tail
    omega

/-- A well-bracketed list of pending jobs eventually leaves the designated pattern. -/
inductive Finishes (slot : Usize → Nat) : List Job → List Pat → Pat → Prop where
  | done {pattern : Pat} : Finishes slot [] [pattern] pattern
  | variable {key : Usize} {jobs : List Job} {stack : List Pat} {out : Pat} :
      Finishes slot jobs (.var (slot key) :: stack) out →
      Finishes slot (.Visit (.Var key) :: jobs) stack out
  | symbol {symbol : Sym} {jobs : List Job} {stack : List Pat} {out : Pat} :
      Finishes slot jobs (.sym symbol :: stack) out →
      Finishes slot (.Visit (.Sym symbol) :: jobs) stack out
  | descend {a b : RawTerm} {jobs : List Job} {stack : List Pat} {out : Pat} :
      Finishes slot (.Visit a :: .Visit b :: .App :: jobs) stack out →
      Finishes slot (.Visit (.App a b) :: jobs) stack out
  | combine {a b : Pat} {jobs : List Job} {stack : List Pat} {out : Pat} :
      Finishes slot jobs (.app a b :: stack) out →
      Finishes slot (.App :: jobs) (b :: a :: stack) out

private theorem finishes_visit (slot : Usize → Nat) (term : RawTerm)
    {jobs : List Job} {stack : List Pat} {out : Pat}
    (rest : Finishes slot jobs (sourcePattern slot term :: stack) out) :
    Finishes slot (.Visit term :: jobs) stack out := by
  induction term generalizing jobs stack with
  | Var key => exact .variable rest
  | Sym symbol => exact .symbol rest
  | App a b ihA ihB => exact .descend (ihA (ihB (.combine rest)))

/-- The std-map boundary enters only through concrete variable, symbol and application
operations. Every successful operation must retain all previous term interpretations. -/
structure CorrectSink {S : Type} (sink : lowering.TermSink S) (valid : S → List Usize → Prop)
    (encoded : S → Usize → Pat → Prop) (slot : Usize → Nat) (footprint : S → Nat) : Prop where
  «variable» : ∀ st key rem, valid st (key :: rem) → footprint st + 1 < Usize.max → sink.«variable» st key ⦃ out =>
    valid out.2 rem ∧ encoded out.2 out.1 (.var (slot key)) ∧
      (∀ id pattern, encoded st id pattern → encoded out.2 id pattern) ∧ footprint out.2 ≤ footprint st + 2 ⦄
  symbol : ∀ st sym rem, valid st rem → (NativeValidationEntry.nameBytes sym).length ≤ Usize.max →
    footprint st + 1 < Usize.max → sink.symbol st sym ⦃ out =>
    valid out.2 rem ∧ encoded out.2 out.1 (.sym sym) ∧
      (∀ id pattern, encoded st id pattern → encoded out.2 id pattern) ∧ footprint out.2 ≤ footprint st + 2 ⦄
  application : ∀ st l r a b rem, valid st rem → encoded st l a → encoded st r b → footprint st < Usize.max →
    sink.application st l r ⦃ out => valid out.2 rem ∧ encoded out.2 out.1 (.app a b) ∧
      (∀ id pattern, encoded st id pattern → encoded out.2 id pattern) ∧ footprint out.2 ≤ footprint st + 1 ⦄

private theorem work_cons (head : Job) (tail : List Job) :
    work (head :: tail) = jobWork head + work tail := rfl

private theorem compile_term_loop_spec {S : Type} (sink : lowering.TermSink S)
    (valid : S → List Usize → Prop) (encoded : S → Usize → Pat → Prop) (slot : Usize → Nat)
    (footprint : S → Nat) (correct : CorrectSink sink valid encoded slot footprint) (target : Pat) (later : List Usize)
    (jobs : Stack Job) (state : S) (results : Stack Usize)
    (pending : List Job) (ids : List Usize) (terms : List Pat)
    (jobsAt : StackAt jobs pending) (resultsAt : StackAt results ids) (goodState : valid state (keys pending ++ later))
    (termsAt : List.Forall₂ (encoded state) ids terms) (remaining : Finishes slot pending terms target)
    (room : work pending + ids.length ≤ Usize.max)
    (arenaRoom : footprint state + work pending ≤ Usize.max) :
    lowering.compile_term_loop sink jobs state results ⦃ out =>
      ∃ id, StackAt out.2 [id] ∧ valid out.1 later ∧ encoded out.1 id target ∧
        (∀ id pat, encoded state id pat → encoded out.1 id pat) ∧
        footprint out.1 ≤ footprint state + work pending ⦄ := by
  let originalPending := pending
  let Good : Stack Job × S × Stack Usize → Prop := fun (jobs, nextState, results) =>
    ∃ pending ids terms, StackAt jobs pending ∧ StackAt results ids ∧ valid nextState (keys pending ++ later) ∧
      List.Forall₂ (encoded nextState) ids terms ∧ Finishes slot pending terms target ∧
      work pending + ids.length ≤ Usize.max ∧
      (∀ id pat, encoded state id pat → encoded nextState id pat) ∧
      footprint nextState + work pending ≤ footprint state + work originalPending
  unfold lowering.compile_term_loop
  apply loop.spec_decr_nat (fun (state : Stack Job × S × Stack Usize) => stackWork state.1) Good
  · rintro ⟨currentJobs, currentSink, currentResults⟩ invariant
    obtain ⟨todo, produced, values, todoAt, producedAt, currentValid, recorded, finish, space, prior, capacity⟩ := invariant
    unfold lowering.compile_term_loop.body
    dsimp only
    cases todo with
    | nil =>
      step with stack_pop_spec currentJobs [] todoAt as ⟨observed, nextJobs, popped⟩
      obtain ⟨noJob, _⟩ := popped
      simp only [noJob]
      cases finish with
      | done =>
        obtain ⟨id, others, exactResult, remainder, rfl⟩ := List.forall₂_cons_right_iff.mp recorded
        have empty : others = [] := List.forall₂_nil_right_iff.mp remainder
        subst others
        exact (WP.spec_ok _).mpr ⟨id, producedAt, by simpa [keys] using currentValid, exactResult, prior, by simpa [work, originalPending] using capacity⟩
    | cons job todo =>
      have measureBefore := stack_work_eq todoAt
      rw [work_cons] at space measureBefore capacity
      have available : footprint currentSink < Usize.max := by
        have positive := job_work_positive job
        dsimp only [originalPending] at capacity
        omega
      step with stack_pop_spec currentJobs (job :: todo) todoAt as ⟨observed, nextJobs, popped⟩
      obtain ⟨head, more⟩ := popped
      simp only [head]
      cases job with
      | Visit term =>
        unfold lowering.schedule_term
        cases term with
        | Var key =>
          cases finish with
          | «variable» remaining =>
            have pushRoom : produced.length < Usize.max := by simp [jobWork, sourceWork] at space; omega
            have varValid : valid currentSink (key :: (keys todo ++ later)) := by
              simpa [keys, jobKeys, sourceKeys] using currentValid
            step with correct.«variable» currentSink key (keys todo ++ later) varValid
              (by simp only [jobWork, sourceWork, originalPending] at capacity; omega)
              as ⟨value, validNext, exactValue, keep, growth⟩
            obtain ⟨id, nextSink⟩ := value
            change footprint nextSink ≤ footprint currentSink + 2 at growth
            step with stack_push_spec currentResults id produced producedAt pushRoom as ⟨nextResults, resultAt⟩
            have mnext := stack_work_eq more
            simp only [jobWork, sourceWork] at space measureBefore capacity
            refine ⟨⟨todo, id :: produced, _, more, resultAt, validNext,
              .cons exactValue (List.Forall₂.imp keep recorded), remaining,
              by simp only [List.length_cons]; omega, fun i p h => keep i p (prior i p h), by omega⟩, ?_⟩
            omega
        | Sym sym =>
          cases finish with
          | symbol remaining =>
            have pushRoom : produced.length < Usize.max := by simp [jobWork, sourceWork] at space; omega
            have symValid : valid currentSink (keys todo ++ later) := by
              simpa [keys, jobKeys, sourceKeys] using currentValid
            step with correct.symbol currentSink sym (keys todo ++ later) symValid
              (by simp only [jobWork, sourceWork, originalPending] at capacity; omega)
              (by simp only [jobWork, sourceWork, originalPending] at capacity; omega)
              as ⟨value, validNext, exactValue, keep, growth⟩
            obtain ⟨id, nextSink⟩ := value
            change footprint nextSink ≤ footprint currentSink + 2 at growth
            step with stack_push_spec currentResults id produced producedAt pushRoom as ⟨nextResults, resultAt⟩
            have mnext := stack_work_eq more
            simp only [jobWork, sourceWork] at space measureBefore capacity
            refine ⟨⟨todo, id :: produced, _, more, resultAt, validNext,
              .cons exactValue (List.Forall₂.imp keep recorded), remaining,
              by simp only [List.length_cons]; omega, fun i p h => keep i p (prior i p h), by omega⟩, ?_⟩
            omega
        | App a b =>
          cases finish with
          | descend remaining =>
            simp only [native_storage.unbox, Std.bind_ok]
            have count := stack_count_le_work todo
            have leftWork := source_work_positive a
            have rightWork := source_work_positive b
            simp only [jobWork, sourceWork] at space measureBefore capacity
            step with stack_push_spec nextJobs .App todo more (by omega) as ⟨appJobs, hasApp⟩
            step with stack_push_spec appJobs (.Visit b) (.App :: todo) hasApp
              (by simp only [List.length_cons]; omega) as ⟨withRight, hasRight⟩
            step with stack_push_spec withRight (.Visit a) (.Visit b :: .App :: todo) hasRight
              (by simp only [List.length_cons]; omega) as ⟨withLeft, hasLeft⟩
            have mnext := stack_work_eq hasLeft
            simp only [work_cons, jobWork] at mnext
            have childValid : valid currentSink (keys (.Visit a :: .Visit b :: .App :: todo) ++ later) := by
              simpa [keys, jobKeys, sourceKeys, List.append_assoc] using currentValid
            refine ⟨⟨_, produced, values, hasLeft, producedAt, childValid, recorded, remaining, ?_, prior, ?_⟩, ?_⟩
            · simp only [work_cons, jobWork]; omega
            · simp only [work_cons, jobWork]; omega
            · omega
      | App =>
        cases finish with
        | @combine a b _ stack _ remaining =>
          obtain ⟨rightId, rightTail, rightExact, rightRecord, rfl⟩ := List.forall₂_cons_right_iff.mp recorded
          obtain ⟨leftId, idTail, leftExact, tailRecord, rfl⟩ := List.forall₂_cons_right_iff.mp rightRecord
          simp only [jobWork, List.length_cons] at space measureBefore capacity
          step with stack_pop_spec currentResults (rightId :: leftId :: idTail) producedAt
            as ⟨rawRight, afterRight, poppedRight⟩
          obtain ⟨rightRead, hasLeft⟩ := poppedRight
          simp only [rightRead, core.option.Option.expect, Result.ofOption, Std.bind_ok]
          step with stack_pop_spec afterRight (leftId :: idTail) hasLeft
            as ⟨rawLeft, afterLeft, poppedLeft⟩
          obtain ⟨leftRead, hasTail⟩ := poppedLeft
          simp only [leftRead, Std.bind_ok]
          have appValid : valid currentSink (keys todo ++ later) := by
            simpa [keys, jobKeys] using currentValid
          step with correct.application currentSink leftId rightId a b (keys todo ++ later) appValid leftExact rightExact available
            as ⟨id, nextSink, validNext, exactValue, keep, growth⟩
          step with stack_push_spec afterLeft id idTail hasTail (by omega) as ⟨nextResults, resultAt⟩
          have mnext := stack_work_eq more
          refine ⟨⟨todo, id :: idTail, _, more, resultAt, validNext,
            .cons exactValue (List.Forall₂.imp keep tailRecord), remaining,
            by simp only [List.length_cons]; omega, fun i p h => keep i p (prior i p h), by omega⟩, ?_⟩
          omega
  · exact ⟨pending, ids, terms, jobsAt, resultsAt, goodState, termsAt, remaining, room, fun _ _ h => h, Nat.le_refl _⟩

/-- The extracted Rust traversal returns the scoped pattern without running out of stack space
under the syntactic work bound. The interning operations are supplied through `CorrectSink`. -/
theorem compile_term_spec {S : Type} (sink : lowering.TermSink S) (valid : S → List Usize → Prop)
    (encoded : S → Usize → Pat → Prop) (slot : Usize → Nat) (footprint : S → Nat)
    (correct : CorrectSink sink valid encoded slot footprint) (state : S) (raw : RawTerm)
    (later : List Usize) (good : valid state (sourceKeys raw ++ later)) (room : sourceWork raw ≤ Usize.max)
    (arenaRoom : footprint state + sourceWork raw ≤ Usize.max) :
    lowering.compile_term sink state raw ⦃ out =>
      valid out.2 later ∧ encoded out.2 out.1 (sourcePattern slot raw) ∧
      (∀ id pat, encoded state id pat → encoded out.2 id pat) ∧
      footprint out.2 ≤ footprint state + sourceWork raw ⦄ := by
  unfold lowering.compile_term
  let emptyJobs : Stack Job := ⟨Vec.new (Option Job), 0#usize⟩
  let emptyTerms : Stack Usize := ⟨Vec.new (Option Usize), 0#usize⟩
  have initialJobs : StackAt emptyJobs [] := ⟨rfl, 0, rfl⟩
  have initialTerms : StackAt emptyTerms [] := ⟨rfl, 0, rfl⟩
  have initial : Finishes slot [.Visit raw] [] (sourcePattern slot raw) :=
    finishes_visit slot raw .done
  have capacity : 0 < Usize.max := (source_work_positive raw).trans_le room
  step with stack_push_spec emptyJobs (.Visit raw) [] initialJobs capacity as ⟨jobs, jobsAt⟩
  step with compile_term_loop_spec sink valid encoded slot footprint correct (sourcePattern slot raw)
    later jobs state emptyTerms [.Visit raw] [] [] jobsAt initialTerms
    (by simpa [keys, jobKeys] using good) .nil initial
    (by simpa only [work, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, Nat.add_zero, jobWork] using room)
    (by simpa [work, jobWork] using arenaRoom)
    as ⟨nextSink, results, id, resultAt, validNext, exactValue, preserved, grows⟩
  step with stack_pop_spec results [id] resultAt as ⟨observed, _, popped⟩
  obtain ⟨isResult, _⟩ := popped
  simp [isResult, core.option.Option.expect, Std.bind_ok, validNext, exactValue]
  exact ⟨preserved, by simpa [work, jobWork] using grows⟩

end RwLogVerified.GraphTermLowering
