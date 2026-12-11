import RwlogAnswers.Funs
import RwLogVerified.Runtime.Term.Control

/-! Exact stack and memo changes from one extracted native reifier frame. -/

namespace RwLogAnswers.ReadbackFlow

open Aeneas Aeneas.Std Result rwlog_answers
open RwLogVerified.Runtime.Term (Taken)

def IfOk {A : Type} (result : core.result.Result A AnswerError) (post : A → Prop) : Prop :=
  match result with
  | .Ok value => post value
  | .Err _ => True

def Writes {K : Type} (old new : K → Option Usize) (keys : List K) (handle : Usize) : Prop :=
  (∀ key ∈ keys, new key = some handle) ∧ (∀ key ∉ keys, new key = old key)

structure StoreLaws {K S : Type} (store : readback.ReadStore S K)
    (memo : S → K → Option Usize) (observed : S → K → readback.Root K → Prop) : Prop where
  lookup : ∀ state key, store.lookup state key ⦃ found => found = memo state key ⦄
  inspect : ∀ state key, store.inspect state key ⦃ result => IfOk result (observed state key) ⦄
  remember : ∀ state key handle, store.remember state key handle ⦃ result after =>
    IfOk result fun _ => Writes (memo state) (memo after) [key] handle ⦄
  varLeaf : ∀ state original cursor slot, store.«variable» state original cursor slot ⦃ result after =>
    IfOk result fun _ => ∃ handle, Writes (memo state) (memo after) [original, cursor] handle ⦄
  symbol : ∀ state original cursor, store.symbol state original cursor ⦃ result after =>
    IfOk result fun _ => ∃ handle, Writes (memo state) (memo after) [original, cursor] handle ⦄
  application : ∀ state original cursor left right, store.application state original cursor left right ⦃ result after =>
    IfOk result fun _ => ∃ handle, Writes (memo state) (memo after) [original, cursor] handle ⦄
  push : ∀ stack frame, store.push stack frame ⦃ result after =>
    IfOk result fun _ => after.val = stack.val ++ [frame] ⦄

inductive Receipt {K S : Type} (memo : S → K → Option Usize)
    (observed : S → K → readback.Root K → Prop) (old : S) :
    List (readback.Frame K) → S → List (readback.Frame K) → Prop where
  | cachedEnter {tail : List (readback.Frame K)} {key : K} {handle : Usize} :
      memo old key = some handle → Receipt memo observed old (tail ++ [.Enter key]) old tail
  | freshEnter {tail : List (readback.Frame K)} {key : K} :
      memo old key = none →
      Receipt memo observed old (tail ++ [.Enter key]) old (tail ++ [.Follow key key])
  | cachedFollow {tail : List (readback.Frame K)} {key cursor : K} {after : S} {handle : Usize} :
      memo old cursor = some handle → Writes (memo old) (memo after) [key] handle →
      Receipt memo observed old (tail ++ [.Follow key cursor]) after tail
  | link {tail : List (readback.Frame K)} {key cursor next : K} :
      memo old cursor = none → observed old cursor (.Link next) →
      Receipt memo observed old (tail ++ [.Follow key cursor]) old (tail ++ [.Follow key next])
  | leaf {tail : List (readback.Frame K)} {key cursor : K} {after : S} {handle : Usize} :
      memo old cursor = none →
      ((∃ slot, observed old cursor (.Variable slot)) ∨ observed old cursor .Symbol) →
      Writes (memo old) (memo after) [key, cursor] handle →
      Receipt memo observed old (tail ++ [.Follow key cursor]) after tail
  | fork {tail : List (readback.Frame K)} {key cursor left right : K} :
      memo old cursor = none → observed old cursor (.Application left right) →
      Receipt memo observed old (tail ++ [.Follow key cursor]) old
        (tail ++ [.Exit key cursor left right, .Enter right, .Enter left])
  | exit {tail : List (readback.Frame K)} {key cursor left right : K} {after : S} {a b out : Usize} :
      memo old left = some a → memo old right = some b → Writes (memo old) (memo after) [key, cursor] out →
      Receipt memo observed old (tail ++ [.Exit key cursor left right]) after tail

private theorem take_last_spec {K : Type} (copy : core.marker.Copy K)
    (stack : alloc.vec.Vec (readback.Frame K)) :
    readback.take_last copy stack ⦃ item tail => Taken stack.val item tail.val ⦄ := by
  rw [readback.take_last, alloc.vec.Vec.is_empty, bind_ok]
  simp only [decide_eq_true_eq]
  split
  · rename_i empty
    have noItems := List.length_eq_zero_iff.mp empty
    exact (WP.spec_ok _).mpr ⟨noItems, noItems⟩
  · step with Usize.sub_spec (x := stack.len) (y := 1#usize) (by scalar_tac) as ⟨top, before⟩
    have inside : top.val < stack.val.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec stack top inside as ⟨item, read⟩
    have shrink : top.val < stack.length := inside
    rw [alloc.vec.Vec.resize, ite_eq_left shrink, bind_ok]
    apply (WP.spec_ok _).mpr
    simp only [WP.uncurry', Taken, alloc.vec.Vec.from_val]
    have last : stack.val.length = top.val + 1 := by scalar_tac
    simp only [List.resize, Nat.zero_le, ite_true, Nat.sub_eq_zero_of_le inside.le,
      List.replicate_zero, List.append_nil, read]
    rw [← List.take_succ_eq_append_getElem inside, ← last, List.take_length]

set_option maxHeartbeats 700000 in
theorem process_receipt {K S : Type} (copy : core.marker.Copy K) {store : readback.ReadStore S K}
    {memo : S → K → Option Usize} {observed : S → K → readback.Root K → Prop}
    (laws : StoreLaws store memo observed) (pending : alloc.vec.Vec (readback.Frame K)) (old : S)
    (nonempty : pending.val ≠ []) :
    readback.process_active copy store pending old ⦃ result next after =>
      IfOk result fun _ => Receipt memo observed old pending.val after next.val ⦄ := by
  rw [readback.process_active]
  step with take_last_spec copy pending as ⟨item, tail, took⟩
  cases item with
  | none => exact (nonempty took.1).elim
  | some item =>
    have splitStack : pending.val = tail.val ++ [item] := took
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases item with
    | Enter key =>
      step with laws.lookup old key as ⟨found, eq⟩
      cases found with
      | some handle =>
        exact (WP.spec_ok _).mpr (by simp only [WP.uncurry', IfOk, splitStack]; exact .cachedEnter eq.symm)
      | none =>
        step with laws.push tail (.Follow key key) as ⟨result, afterPush, exactPush⟩
        cases result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
        | Ok value =>
          simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
          rw [splitStack, show afterPush.val = tail.val ++ [.Follow key key] from exactPush]
          exact .freshEnter eq.symm
    | Follow key cursor =>
      step with laws.lookup old cursor as ⟨found, lookup⟩
      cases found with
      | some handle =>
        step with laws.remember old key handle as ⟨result, after, written⟩
        cases result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
        | Ok value =>
          simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
          rw [splitStack]
          exact .cachedFollow lookup.symm written
      | none =>
        step with laws.inspect old cursor as ⟨result, inspected⟩
        cases result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
        | Ok head =>
          cases head with
          | Link next =>
            step with laws.push tail (.Follow key next) as ⟨result, nextStack, placed⟩
            cases result with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
            | Ok value =>
              simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
              rw [splitStack, show nextStack.val = tail.val ++ [.Follow key next] from placed]
              exact .link lookup.symm inspected
          | Variable slot =>
            step with laws.varLeaf old key cursor slot as ⟨result, after, written⟩
            cases result with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
            | Ok value =>
              obtain ⟨handle, saved⟩ := written
              simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
              rw [splitStack]
              exact .leaf lookup.symm (.inl ⟨slot, inspected⟩) saved
          | Symbol =>
            step with laws.symbol old key cursor as ⟨result, after, written⟩
            cases result with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
            | Ok value =>
              obtain ⟨handle, saved⟩ := written
              simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
              rw [splitStack]
              exact .leaf lookup.symm (.inr inspected) saved
          | Application l r =>
            step with laws.push tail (.Exit key cursor l r) as ⟨result, booked, saved⟩
            cases result with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
            | Ok value =>
              step with laws.push booked (.Enter r) as ⟨result, rightStack, rightSaved⟩
              cases result with
              | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
              | Ok value =>
                step with laws.push rightStack (.Enter l) as ⟨result, nextStack, leftSaved⟩
                cases result with
                | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
                | Ok value =>
                  have place : nextStack.val = tail.val ++ [.Exit key cursor l r, .Enter r, .Enter l] := by
                    rw [leftSaved, rightSaved, saved, List.append_assoc, List.append_assoc]
                    rfl
                  simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
                  rw [splitStack, place]
                  exact .fork lookup.symm inspected
    | Exit key cursor left right =>
      step with laws.lookup old left as ⟨foundLeft, leftAt⟩
      cases foundLeft with
      | none => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
      | some a =>
        step with laws.lookup old right as ⟨foundRight, rightAt⟩
        cases foundRight with
        | none => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
        | some b =>
          step with laws.application old key cursor a b as ⟨result, after, written⟩
          cases result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok, IfOk]
          | Ok value =>
            obtain ⟨handle, saved⟩ := written
            simp only [bind_ok, WP.spec_ok, WP.uncurry', IfOk]
            rw [splitStack]
            exact .exit leftAt.symm rightAt.symm saved

def startupStack {K : Type} (before : List (readback.Frame K)) (root : K) : List (readback.Frame K) :=
  match before with
  | [] => [.Enter root]
  | _ :: _ => before

def ReturnedAt {K : Type} (root : K) (memo : K → Option Usize) (stack : List (readback.Frame K)) :
    Option Usize → Prop
  | none => stack ≠ []
  | some handle => stack = [] ∧ memo root = some handle

theorem service_receipt {K S : Type} (copy : core.marker.Copy K) {store : readback.ReadStore S K}
    {memo : S → K → Option Usize} {observed : S → K → readback.Root K → Prop}
    (laws : StoreLaws store memo observed) (pending : alloc.vec.Vec (readback.Frame K)) (old : S) (root : K) :
    readback.service copy store pending old root ⦃ result next after =>
      IfOk result fun output =>
        Receipt memo observed old (startupStack pending.val root) after next.val ∧ ReturnedAt root (memo after) next.val output ⦄ := by
  have nonEmpty (haveItems : pending.val ≠ []) : startupStack pending.val root = pending.val := by
    cases earlier : pending.val
    · exact (haveItems earlier).elim
    · rfl
  rw [readback.service, alloc.vec.Vec.is_empty, bind_ok]
  simp only [decide_eq_true_eq]
  split
  · rename_i empty
    have noItems : pending.val = [] := List.length_eq_zero_iff.mp empty
    have starting : startupStack pending.val root = [.Enter root] := by simp [noItems, startupStack]
    step with laws.lookup old root as ⟨found, keyAt⟩
    cases found with
    | some handle =>
      apply (WP.spec_ok _).mpr
      simp only [WP.uncurry', IfOk, ReturnedAt, noItems, startupStack]
      exact ⟨Receipt.cachedEnter (tail := []) keyAt.symm, trivial, keyAt.symm⟩
    | none =>
      step with laws.push pending (.Enter root) as ⟨result, seeded, put⟩
      cases result with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk]
      | Ok value =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have seededAt : seeded.val = [.Enter root] := by simpa only [IfOk, noItems, List.nil_append] using put
        step with process_receipt copy laws seeded old (by simp [seededAt]) as ⟨result, next, after, progressed⟩
        cases result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk]
        | Ok value =>
          have receipt : Receipt memo observed old (startupStack pending.val root) after next.val := by
            rw [starting, ← seededAt]
            exact progressed
          simp only [alloc.vec.Vec.is_empty, bind_ok]
          simp only [decide_eq_true_eq]
          split
          · rename_i ended
            step with laws.lookup after root as ⟨moved, resultAt⟩
            cases moved with
            | none => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk]
            | some handle =>
              simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok, WP.uncurry', IfOk, ReturnedAt]
              exact ⟨receipt, List.length_eq_zero_iff.mp ended, resultAt.symm⟩
          · rename_i pendingWork
            exact (WP.spec_ok _).mpr ⟨receipt, fun none => pendingWork (List.length_eq_zero_iff.mpr none)⟩
  · rename_i haveItems
    have seen : pending.val ≠ [] := fun empty => haveItems (List.length_eq_zero_iff.mpr empty)
    step with process_receipt copy laws pending old seen as ⟨result, next, after, progressed⟩
    cases result with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk]
    | Ok value =>
      have receipt : Receipt memo observed old (startupStack pending.val root) after next.val := by
        rw [nonEmpty seen]
        exact progressed
      simp only [core.result.Result.Insts.CoreOpsTry.branch, alloc.vec.Vec.is_empty, bind_ok]
      simp only [decide_eq_true_eq]
      split
      · rename_i ended
        step with laws.lookup after root as ⟨moved, resultAt⟩
        cases moved with
        | none => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, IfOk]
        | some handle =>
          simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok, WP.uncurry', IfOk, ReturnedAt]
          exact ⟨receipt, List.length_eq_zero_iff.mp ended, resultAt.symm⟩
      · rename_i pendingWork
        exact (WP.spec_ok _).mpr ⟨receipt, fun none => pendingWork (List.length_eq_zero_iff.mpr none)⟩

end RwLogAnswers.ReadbackFlow
