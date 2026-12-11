import RwLogVerified.GraphLowering
import RwLog.Trusted.Syntax
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Forall2

/-! Refinement of the native owned traversal of scoped source terms. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_graph RwLog

namespace RwLogVerified.GraphTermLowering

abbrev Stack := lowering.Stack
abbrev Job := lowering.TermJob
abbrev RawTerm := source.SourceTerm

/-- Occupied stack cells are in reverse order. Every spare cell is empty. -/
def StackAt {T : Type} (stack : Stack T) (items : List T) : Prop :=
  stack.used.val = items.length ∧ ∃ spare : Nat,
    stack.slots.val = items.reverse.map some ++ List.replicate spare none

private theorem stack_push_spec {T : Type} (stack : Stack T) (item : T) (items : List T)
    (known : StackAt stack items) (room : items.length < Usize.max) :
    lowering.stack_push stack item ⦃ next => StackAt next (item :: items) ⦄ := by
  obtain ⟨used, spare, slots⟩ := known
  have lengthSlots : stack.slots.val.length = items.length + spare := by simp [slots]
  have stored : (if stack.used = stack.slots.len then Vec.push stack.slots (some item) else do
      let (_, write) ← Vec.index_mut_usize stack.slots stack.used
      ok (write (some item))) ⦃ out => ∃ spare : Nat,
        out.val = (item :: items).reverse.map some ++ List.replicate spare none ⦄ := by
    split
    · rename_i full
      have noSpare : spare = 0 := by scalar_tac
      step with Vec.push_spec stack.slots (some item) (by omega) as ⟨next, appended⟩
      exact ⟨0, by simp [appended, slots, noSpare]⟩
    · rename_i notFull
      have available : 0 < spare := by scalar_tac
      have inside : stack.used.val < stack.slots.val.length := by omega
      step with Vec.index_mut_usize_spec stack.slots stack.used inside as ⟨old, write, read, writeEq⟩
      refine ⟨spare - 1, ?_⟩
      simp only [writeEq, Vec.set_val_eq, slots, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil]
      have eqLength : stack.used.val = (items.reverse.map some).length := by simp [used]
      rw [List.set_append_right _ _ eqLength.ge, Nat.sub_eq_zero_of_le eqLength.le]
      cases spare with
      | zero => omega
      | succ rest => simp [List.replicate_succ, List.append_assoc]
  unfold lowering.stack_push
  step with stored as ⟨next, spareNext, slotsNext⟩
  step with Usize.add_spec (x := stack.used) (y := 1#usize) (by scalar_tac) as ⟨count, countEq⟩
  exact ⟨by simp [countEq, used], spareNext, slotsNext⟩

private theorem stack_pop_spec {T : Type} (stack : Stack T) (items : List T)
    (known : StackAt stack items) : lowering.stack_pop stack ⦃ out =>
      match items with
      | [] => out.1 = none ∧ StackAt out.2 []
      | top :: tail => out.1 = some top ∧ StackAt out.2 tail ⦄ := by
  obtain ⟨used, spare, slots⟩ := known
  have lengthSlots : stack.slots.val.length = items.length + spare := by simp [slots]
  unfold lowering.stack_pop
  split
  · rename_i empty
    have noItems : items = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    subst items
    exact (WP.spec_ok _).mpr ⟨rfl, used, spare, slots⟩
  · rename_i notEmpty
    cases items with
    | nil => simp at used; scalar_tac
    | cons top tail =>
      have positive : 0 < stack.used.val := by simp [used]
      step with Usize.sub_spec (x := stack.used) (y := 1#usize) (by scalar_tac) as ⟨after, afterEq⟩
      have afterLen : after.val = tail.length := by simp [afterEq, used]
      have inside : after.val < stack.slots.val.length := by simp only [List.length_cons] at lengthSlots; omega
      step with Vec.index_mut_usize_spec stack.slots after inside as ⟨old, write, read, writeEq⟩
      have side : stack.slots.val = tail.reverse.map some ++ (some top :: List.replicate spare none) := by
        simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] using slots
      have indexEq : after.val = (tail.reverse.map some).length := by simp [afterLen]
      have found : old = some top := by
        apply Option.some.inj
        rw [read, ← List.getElem?_eq_getElem inside, side, List.getElem?_append_right indexEq.ge,
          Nat.sub_eq_zero_of_le indexEq.le]
        rfl
      refine ⟨found, afterLen, spare + 1, ?_⟩
      simp only [writeEq, Vec.set_val_eq, side]
      rw [List.set_append_right _ _ indexEq.ge, Nat.sub_eq_zero_of_le indexEq.le]
      simp [List.replicate_succ]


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

/-- Each visited leaf costs one step; an application has a visit and an assembly step. -/
def sourceWork : RawTerm → Nat
  | .Var _ | .Sym _ => 1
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
    (encoded : S → Usize → Pat → Prop) (slot : Usize → Nat) : Prop where
  «variable» : ∀ st key rem, valid st (key :: rem) → sink.«variable» st key ⦃ out =>
    valid out.2 rem ∧ encoded out.2 out.1 (.var (slot key)) ∧
      ∀ id pattern, encoded st id pattern → encoded out.2 id pattern ⦄
  symbol : ∀ st sym rem, valid st rem → sink.symbol st sym ⦃ out =>
    valid out.2 rem ∧ encoded out.2 out.1 (.sym sym) ∧
      ∀ id pattern, encoded st id pattern → encoded out.2 id pattern ⦄
  application : ∀ st l r a b rem, valid st rem → encoded st l a → encoded st r b →
    sink.application st l r ⦃ out => valid out.2 rem ∧ encoded out.2 out.1 (.app a b) ∧
      ∀ id pattern, encoded st id pattern → encoded out.2 id pattern ⦄

private theorem work_cons (head : Job) (tail : List Job) :
    work (head :: tail) = jobWork head + work tail := rfl

private theorem compile_term_loop_spec {S : Type} (sink : lowering.TermSink S)
    (valid : S → List Usize → Prop) (encoded : S → Usize → Pat → Prop) (slot : Usize → Nat)
    (correct : CorrectSink sink valid encoded slot) (target : Pat) (later : List Usize)
    (jobs : Stack Job) (state : S) (results : Stack Usize)
    (pending : List Job) (ids : List Usize) (terms : List Pat)
    (jobsAt : StackAt jobs pending) (resultsAt : StackAt results ids) (goodState : valid state (keys pending ++ later))
    (termsAt : List.Forall₂ (encoded state) ids terms) (remaining : Finishes slot pending terms target)
    (room : work pending + ids.length ≤ Usize.max) :
    lowering.compile_term_loop sink jobs state results ⦃ out =>
      ∃ id, StackAt out.2 [id] ∧ valid out.1 later ∧ encoded out.1 id target ∧
        (∀ id pat, encoded state id pat → encoded out.1 id pat) ⦄ := by
  let Good : Stack Job × S × Stack Usize → Prop := fun (jobs, nextState, results) =>
    ∃ pending ids terms, StackAt jobs pending ∧ StackAt results ids ∧ valid nextState (keys pending ++ later) ∧
      List.Forall₂ (encoded nextState) ids terms ∧ Finishes slot pending terms target ∧
      work pending + ids.length ≤ Usize.max ∧
      (∀ id pat, encoded state id pat → encoded nextState id pat)
  unfold lowering.compile_term_loop
  apply loop.spec_decr_nat (fun (state : Stack Job × S × Stack Usize) => stackWork state.1) Good
  · rintro ⟨currentJobs, currentSink, currentResults⟩ invariant
    obtain ⟨todo, produced, values, todoAt, producedAt, currentValid, recorded, finish, space, prior⟩ := invariant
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
        exact (WP.spec_ok _).mpr ⟨id, producedAt, by simpa [keys] using currentValid, exactResult, prior⟩
    | cons job todo =>
      have measureBefore := stack_work_eq todoAt
      rw [work_cons] at space measureBefore
      step with stack_pop_spec currentJobs (job :: todo) todoAt as ⟨observed, nextJobs, popped⟩
      obtain ⟨head, more⟩ := popped
      simp only [head]
      cases job with
      | Visit term =>
        cases term with
        | Var key =>
          cases finish with
          | «variable» remaining =>
            have pushRoom : produced.length < Usize.max := by simp [jobWork, sourceWork] at space; omega
            have varValid : valid currentSink (key :: (keys todo ++ later)) := by
              simpa [keys, jobKeys, sourceKeys] using currentValid
            step with correct.«variable» currentSink key (keys todo ++ later) varValid as ⟨id, nextSink, validNext, exactValue, keep⟩
            step with stack_push_spec currentResults id produced producedAt pushRoom as ⟨nextResults, resultAt⟩
            have mnext := stack_work_eq more
            simp only [jobWork, sourceWork] at space measureBefore
            refine ⟨⟨todo, id :: produced, _, more, resultAt, validNext,
              .cons exactValue (List.Forall₂.imp keep recorded), remaining,
              by simp only [List.length_cons]; omega, fun i p h => keep i p (prior i p h)⟩, ?_⟩
            omega
        | Sym sym =>
          cases finish with
          | symbol remaining =>
            have pushRoom : produced.length < Usize.max := by simp [jobWork, sourceWork] at space; omega
            have symValid : valid currentSink (keys todo ++ later) := by
              simpa [keys, jobKeys, sourceKeys] using currentValid
            step with correct.symbol currentSink sym (keys todo ++ later) symValid as ⟨id, nextSink, validNext, exactValue, keep⟩
            step with stack_push_spec currentResults id produced producedAt pushRoom as ⟨nextResults, resultAt⟩
            have mnext := stack_work_eq more
            simp only [jobWork, sourceWork] at space measureBefore
            refine ⟨⟨todo, id :: produced, _, more, resultAt, validNext,
              .cons exactValue (List.Forall₂.imp keep recorded), remaining,
              by simp only [List.length_cons]; omega, fun i p h => keep i p (prior i p h)⟩, ?_⟩
            omega
        | App a b =>
          cases finish with
          | descend remaining =>
            have count := stack_count_le_work todo
            have leftWork := source_work_positive a
            have rightWork := source_work_positive b
            simp only [jobWork, sourceWork] at space measureBefore
            step with stack_push_spec nextJobs .App todo more (by omega) as ⟨appJobs, hasApp⟩
            step with stack_push_spec appJobs (.Visit b) (.App :: todo) hasApp
              (by simp only [List.length_cons]; omega) as ⟨withRight, hasRight⟩
            step with stack_push_spec withRight (.Visit a) (.Visit b :: .App :: todo) hasRight
              (by simp only [List.length_cons]; omega) as ⟨withLeft, hasLeft⟩
            have mnext := stack_work_eq hasLeft
            simp only [work_cons, jobWork] at mnext
            have childValid : valid currentSink (keys (.Visit a :: .Visit b :: .App :: todo) ++ later) := by
              simpa [keys, jobKeys, sourceKeys, List.append_assoc] using currentValid
            refine ⟨⟨_, produced, values, hasLeft, producedAt, childValid, recorded, remaining, ?_, prior⟩, ?_⟩
            · simp only [work_cons, jobWork]; omega
            · omega
      | App =>
        cases finish with
        | @combine a b _ stack _ remaining =>
          obtain ⟨rightId, rightTail, rightExact, rightRecord, rfl⟩ := List.forall₂_cons_right_iff.mp recorded
          obtain ⟨leftId, idTail, leftExact, tailRecord, rfl⟩ := List.forall₂_cons_right_iff.mp rightRecord
          simp only [jobWork, List.length_cons] at space measureBefore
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
          step with correct.application currentSink leftId rightId a b (keys todo ++ later) appValid leftExact rightExact
            as ⟨id, nextSink, validNext, exactValue, keep⟩
          step with stack_push_spec afterLeft id idTail hasTail (by omega) as ⟨nextResults, resultAt⟩
          have mnext := stack_work_eq more
          refine ⟨⟨todo, id :: idTail, _, more, resultAt, validNext,
            .cons exactValue (List.Forall₂.imp keep tailRecord), remaining,
            by simp only [List.length_cons]; omega, fun i p h => keep i p (prior i p h)⟩, ?_⟩
          omega
  · exact ⟨pending, ids, terms, jobsAt, resultsAt, goodState, termsAt, remaining, room, fun _ _ h => h⟩

/-- The extracted Rust traversal returns the scoped pattern without running out of stack space
under the syntactic work bound. The interning operations are supplied through `CorrectSink`. -/
theorem compile_term_spec {S : Type} (sink : lowering.TermSink S) (valid : S → List Usize → Prop)
    (encoded : S → Usize → Pat → Prop) (slot : Usize → Nat)
    (correct : CorrectSink sink valid encoded slot) (state : S) (raw : RawTerm)
    (later : List Usize) (good : valid state (sourceKeys raw ++ later)) (room : sourceWork raw ≤ Usize.max) :
    lowering.compile_term sink state raw ⦃ out =>
      valid out.2 later ∧ encoded out.2 out.1 (sourcePattern slot raw) ∧
      (∀ id pat, encoded state id pat → encoded out.2 id pat) ⦄ := by
  unfold lowering.compile_term
  let emptyJobs : Stack Job := ⟨Vec.new (Option Job), 0#usize⟩
  let emptyTerms : Stack Usize := ⟨Vec.new (Option Usize), 0#usize⟩
  have initialJobs : StackAt emptyJobs [] := ⟨rfl, 0, rfl⟩
  have initialTerms : StackAt emptyTerms [] := ⟨rfl, 0, rfl⟩
  have initial : Finishes slot [.Visit raw] [] (sourcePattern slot raw) :=
    finishes_visit slot raw .done
  have capacity : 0 < Usize.max := (source_work_positive raw).trans_le room
  step with stack_push_spec emptyJobs (.Visit raw) [] initialJobs capacity as ⟨jobs, jobsAt⟩
  step with compile_term_loop_spec sink valid encoded slot correct (sourcePattern slot raw)
    later jobs state emptyTerms [.Visit raw] [] [] jobsAt initialTerms
    (by simpa [keys, jobKeys] using good) .nil initial
    (by simpa only [work, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, Nat.add_zero, jobWork] using room)
    as ⟨nextSink, results, id, resultAt, validNext, exactValue, preserved⟩
  step with stack_pop_spec results [id] resultAt as ⟨observed, _, popped⟩
  obtain ⟨isResult, _⟩ := popped
  simp [isResult, core.option.Option.expect, Std.bind_ok, validNext, exactValue]
  exact preserved

end RwLogVerified.GraphTermLowering
