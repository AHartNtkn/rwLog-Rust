import RwLogVerified.DirectTerm.Measure

/-! Expansion rank charges held DFS work and memo retirement. A vector
memo can skip work or record at most one additional completed visit. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term

def Ranks (nodes : Slice Node) (names : Nat → Sym) (bank : Slice (Option View)) (rank : View → Nat) : Prop :=
  ∀ v, ValidView nodes names bank.val.length v → ViewRank nodes names bank v (rank v)

theorem rank_hop {nodes : Slice Node} {names : Nat → Sym} {bank : Slice (Option View)} {rank : View → Nat}
    (ranks : Ranks nodes names bank rank) {before next : View}
    (known : ValidView nodes names bank.val.length before) (edge : Link nodes bank before next) :
    rank next < rank before := by
  obtain ⟨n, decreases, decoded⟩ := (ranks before known).hop_lt edge
  obtain ⟨term, out, original, expansion⟩ := decoded
  rw [(ranks next ⟨term, original⟩).unique ⟨term, out, original, expansion⟩]
  exact decreases

theorem rank_app {nodes : Slice Node} {names : Nat → Sym} {bank : Slice (Option View)} {rank : View → Nat}
    (ranks : Ranks nodes names bank rank) {root left right : View}
    (known : ValidView nodes names bank.val.length root) (head : HeadAt nodes bank.val.length root (.App left right)) :
    rank root = rank left + rank right + 1 := by
  obtain ⟨l, r, ⟨lhs, a, rawL, readL⟩, ⟨rhs, b, rawR, readR⟩, rooted⟩ := (ranks root known).app_sum head
  rw [(ranks left ⟨lhs, rawL⟩).unique ⟨lhs, a, rawL, readL⟩,
    (ranks right ⟨rhs, rawR⟩).unique ⟨rhs, b, rawR, readR⟩]
  exact rooted

def frameCost (rank : View → Nat) : ScanFrame → Nat
  | .Visit view => 3 * rank view
  | .Finish _ => 2

def scanWork (rank : View → Nat) (state : KernelState) : Nat :=
  (state.occurs.val.map (frameCost rank)).sum + state.memo.val.length

def SmallerScan (rank : View → Nat) (before : KernelState) (phase : Phase) (after : KernelState) : Prop :=
  match phase with
  | .Occurs _ _ => scanWork rank after < scanWork rank before
  | _ => True

theorem scan_visit_valid {valid test : View → Prop} {stack : List ScanFrame} {v : View}
    (sound : SoundStack valid test stack) (queued : (.Visit v : ScanFrame) ∈ stack) : valid v := by
  induction sound with
  | nil => exact (List.not_mem_nil queued).elim
  | visit decoded _ ih =>
    rcases List.mem_cons.mp queued with same | there
    · exact direct.ScanFrame.Visit.inj same ▸ decoded
    · exact ih there
  | finish _ _ _ ih =>
    rcases List.mem_cons.mp queued with impossible | there
    · cases impossible
    · exact ih there

/-- The actual vector occurs machine strictly reduces weighted DFS work
until it writes a binding or reports a contradiction. -/
theorem scan_work_spec (nodes : Slice Node) (names : Nat → Sym) (rank : View → Nat)
    (before : KernelState) (target : Usize) (rhs : View)
    (ranks : Ranks nodes names before.bindings.deref rank)
    (valid : ∀ v, (.Visit v : ScanFrame) ∈ before.occurs.val → ValidView nodes names before.bindings.deref.val.length v)
    (inside : target.val < before.bindings.val.length)
    (room : before.occurs.val.length + 2 ≤ Usize.max) :
    direct.Kernel.scan_occurs before nodes target rhs ⦃ phase after => SmallerScan rank before phase after ⦄ := by
  rw [direct.Kernel.scan_occurs]
  step with take_last_spec _ before.occurs as ⟨frame, rest, popped⟩
  cases frame with
  | none =>
    obtain ⟨empty, tail⟩ := popped
    step with take_last_spec _ before.memo as ⟨top, kept, memo⟩
    cases top with
    | none =>
      simp
      step with alloc.vec.Vec.index_mut_usize_spec before.bindings target inside as ⟨old, write, _, changeCell⟩
      trivial
    | some node =>
      change before.memo.val = kept.val ++ [node] at memo
      simp [SmallerScan, scanWork, empty, tail, memo]
  | some frame =>
    have stackEq : before.occurs.val = rest.val ++ [frame] := popped
    have space : rest.val.length + 3 ≤ Usize.max := by
      simp [stackEq] at room
      omega
    have costBefore : scanWork rank before = (rest.val.map (frameCost rank)).sum + frameCost rank frame +
        before.memo.val.length := by simp [scanWork, stackEq]
    have less (frames : alloc.vec.Vec ScanFrame) (extra : List ScanFrame)
        (contents : frames.val = rest.val ++ extra) (memo : alloc.vec.Vec View)
        (strict : (extra.map (frameCost rank)).sum + memo.val.length < frameCost rank frame + before.memo.val.length) :
        scanWork rank { before with occurs := frames, memo } < scanWork rank before := by
      rw [costBefore]
      simp only [scanWork, contents, List.map_append, List.sum_append]
      omega
    cases frame with
    | Finish candidate =>
      step with remember_state_spec before.memo candidate as ⟨memo, _, added⟩
      exact less rest [] (by simp) memo (by simp [frameCost]; omega)
    | Visit candidate =>
      have well := valid candidate (by simp [stackEq])
      have positive := (ranks candidate well).positive
      step with contains_spec before.memo.deref candidate as ⟨found, membership⟩
      cases found with
      | true =>
        exact (WP.spec_ok _).mpr (less rest [] (by simp) before.memo (by simp [frameCost]; omega))
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step with hop_spec nodes before.bindings.deref candidate as ⟨result, read⟩
        cases result with
        | Err why => exact (WP.spec_ok _).mpr trivial
        | Ok hop =>
          cases hop with
          | Link next =>
            have weight := rank_hop ranks well read
            step with alloc.vec.Vec.push_spec rest (.Finish candidate) (by scalar_tac) as ⟨held, marked⟩
            step with alloc.vec.Vec.push_spec held (.Visit next) (by simp [marked]; scalar_tac) as ⟨extended, moved⟩
            exact less extended [.Finish candidate, .Visit next] (by simp [moved, marked, List.append_assoc])
              before.memo (by simp [frameCost]; omega)
          | Ready head =>
            cases head with
            | Var found =>
              by_cases same : found = target
              · simp [same, SmallerScan]
              · simp [same]
                step with remember_state_spec before.memo candidate as ⟨memo, _, added⟩
                exact less rest [] (by simp) memo (by simp [frameCost]; omega)
            | Sym code =>
              step with remember_state_spec before.memo candidate as ⟨memo, _, added⟩
              exact less rest [] (by simp) memo (by simp [frameCost]; omega)
            | App left right =>
              have weight := rank_app ranks well read.1
              step with alloc.vec.Vec.push_spec rest (.Finish candidate) (by scalar_tac) as ⟨held, marked⟩
              step with alloc.vec.Vec.push_spec held (.Visit right) (by simp [marked]; scalar_tac) as ⟨next, moved⟩
              step with alloc.vec.Vec.push_spec next (.Visit left) (by simp [moved, marked]; scalar_tac) as ⟨extended, added⟩
              exact less extended [.Finish candidate, .Visit right, .Visit left]
                (by simp [added, moved, marked, List.append_assoc]) before.memo (by simp [frameCost]; omega)

end RwLogVerified.Runtime.Term
