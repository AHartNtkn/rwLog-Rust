import RwLogAnswers.OccursBudget
import RwLogVerified.Runtime.Term.Occurs

/-! The extracted occurs update emits the exact stack and memo changes
used in the distinct-visit accounting. -/

namespace RwLogAnswers.OccursBudget

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

inductive ScanReceipt (nodes : Slice Node) (env : Slice (Option View))
    (target : Usize) (rhs : View) :
    List ScanFrame → Set View → Phase → List ScanFrame → Set View → Prop where
  | hit {stack : List ScanFrame} {memo : Set View} {key : View} :
      key ∈ memo → ScanReceipt nodes env target rhs (stack ++ [.Visit key]) memo (.Occurs target rhs) stack memo
  | leaf {stack : List ScanFrame} {memo : Set View} {key : View} :
      key ∉ memo → ScanReceipt nodes env target rhs (stack ++ [.Visit key]) memo
        (.Occurs target rhs) stack (insert key memo)
  | link {stack : List ScanFrame} {memo : Set View} {key next : View} :
      key ∉ memo → Link nodes env key next →
      ScanReceipt nodes env target rhs (stack ++ [.Visit key]) memo (.Occurs target rhs)
        (stack ++ [.Finish key, .Visit next]) memo
  | application {stack : List ScanFrame} {memo : Set View} {key left right : View} :
      key ∉ memo → HeadAt nodes env.val.length key (.App left right) →
      ScanReceipt nodes env target rhs (stack ++ [.Visit key]) memo (.Occurs target rhs)
        (stack ++ [.Finish key, .Visit right, .Visit left]) memo
  | finish {stack : List ScanFrame} {memo : Set View} {key : View} :
      ScanReceipt nodes env target rhs (stack ++ [.Finish key]) memo (.Occurs target rhs) stack (insert key memo)
  | erase {memo : Set View} {key : View} :
      key ∈ memo → ScanReceipt nodes env target rhs [] memo (.Occurs target rhs) [] (memo \ {key})
  | commit {memo : Set View} : ScanReceipt nodes env target rhs [] memo .Pending [] ∅
  | refute {stack : List ScanFrame} {memo : Set View} {key : View} :
      ScanReceipt nodes env target rhs (stack ++ [.Visit key]) memo (.Done .NoSolution) stack memo

theorem native_scan_receipt {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (state : KernelState M) (target : Usize) (rhs : View)
    (inside : target.val < state.bindings.val.length)
    (room : state.occurs.val.length + 2 ≤ Usize.max)
    (valid : ∀ v, (.Visit v : ScanFrame) ∈ state.occurs.val →
      ∃ head, HeadAt nodes state.bindings.deref.val.length v head) :
    unify.Unification.scan_occurs impl state nodes target rhs ⦃ phase after =>
      ScanReceipt nodes state.bindings.deref target rhs state.occurs.val (members state.memo)
        phase after.occurs.val (members after.memo) ⦄ := by
  rw [unify.Unification.scan_occurs]
  step with take_last_spec _ state.occurs as ⟨entry, tail, taken⟩
  cases entry with
  | none =>
    obtain ⟨beforeEmpty, afterEmpty⟩ := taken
    step with laws.discardOne state.memo as ⟨removed, memo, effect⟩
    cases removed with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      simp only [Bool.false_eq_true, ite_false] at effect
      step with alloc.vec.Vec.index_mut_usize_spec state.bindings target inside as ⟨old, write, _, _⟩
      rw [beforeEmpty, afterEmpty, effect.2]
      exact .commit
    | true =>
      obtain ⟨v, member, erased⟩ := effect
      apply (WP.spec_ok _).mpr
      simp only [WP.uncurry', beforeEmpty, afterEmpty, erased]
      exact .erase member
  | some frame =>
    have splitStack : state.occurs.val = tail.val ++ [frame] := taken
    have stackCount : state.occurs.val.length = tail.val.length + 1 := by simp [splitStack]
    have available : tail.val.length + 3 ≤ Usize.max := by omega
    cases frame with
    | Finish candidate =>
      step with laws.remember state.memo candidate as ⟨memo, stored⟩
      rw [splitStack, stored]
      exact .finish
    | Visit candidate =>
      have head := valid candidate (by simp [splitStack])
      step with laws.contains state.memo candidate as ⟨found, inMemo⟩
      cases found with
      | true =>
        apply (WP.spec_ok _).mpr
        simp only [WP.uncurry', splitStack]
        exact .hit (inMemo.mp rfl)
      | false =>
        have miss : candidate ∉ members state.memo := by
          intro seen
          cases inMemo.mpr seen
        simp only [Bool.false_eq_true, ite_false]
        step with hop_spec nodes state.bindings.deref candidate as ⟨answer, observed⟩
        cases answer with
        | Err reason =>
          cases reason with
          | Limit => exact observed.elim
          | Malformed => exact (observed head).elim
        | Ok hop =>
          cases hop with
          | Link next =>
            step with alloc.vec.Vec.push_spec tail (.Finish candidate) (by scalar_tac) as ⟨finish, placedFinish⟩
            step with alloc.vec.Vec.push_spec finish (.Visit next) (by simp [placedFinish]; scalar_tac)
              as ⟨stack, placedNext⟩
            have positioned : stack.val = tail.val ++ [.Finish candidate, .Visit next] := by
              rw [placedNext, placedFinish, List.append_assoc]
              rfl
            rw [splitStack, positioned]
            exact .link miss observed
          | Ready shape =>
            cases shape with
            | Var found =>
              dsimp only
              split
              · apply (WP.spec_ok _).mpr
                simp only [WP.uncurry', splitStack]
                exact .refute
              · step with laws.remember state.memo candidate as ⟨memo, stored⟩
                rw [splitStack, stored]
                exact .leaf miss
            | Sym code =>
              step with laws.remember state.memo candidate as ⟨memo, stored⟩
              rw [splitStack, stored]
              exact .leaf miss
            | App left right =>
              step with alloc.vec.Vec.push_spec tail (.Finish candidate) (by scalar_tac)
                as ⟨finish, placedFinish⟩
              step with alloc.vec.Vec.push_spec finish (.Visit right) (by simp [placedFinish]; scalar_tac)
                as ⟨next, placedRight⟩
              step with alloc.vec.Vec.push_spec next (.Visit left)
                (by simp [placedRight, placedFinish]; scalar_tac) as ⟨stack, placedLeft⟩
              have positioned : stack.val = tail.val ++ [.Finish candidate, .Visit right, .Visit left] := by
                rw [placedLeft, placedRight, placedFinish, List.append_assoc, List.append_assoc]
                rfl
              rw [splitStack, positioned]
              exact .application miss observed.1

end RwLogAnswers.OccursBudget
