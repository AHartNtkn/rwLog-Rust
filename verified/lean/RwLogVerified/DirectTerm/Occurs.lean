import RwLogVerified.DirectTerm.Model
import RwLogVerified.DirectTerm.Control

/-! The extracted occurs traversal preserves the exact pending occurrence search. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_certificate.rwlog_term RwLog

def ValidView (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (v : View) : Prop :=
  ∃ t, TermAt nodes symbol width v t

theorem valid_head {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v : View}
    (known : ValidView nodes symbol width v) : ∃ head, HeadAt nodes width v head := by
  obtain ⟨_, valid⟩ := known
  cases valid with
  | var root => exact ⟨_, root⟩
  | sym root => exact ⟨_, root⟩
  | app root _ _ => exact ⟨_, root⟩

theorem app_parts {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v l r : View}
    (root : HeadAt nodes width v (.App l r)) (known : ValidView nodes symbol width v) :
    ∃ a b, TermAt nodes symbol width l a ∧ TermAt nodes symbol width r b := by
  obtain ⟨_, valid⟩ := known
  cases valid with
  | var other => cases head_unique root other
  | sym other => cases head_unique root other
  | app other left right =>
    obtain ⟨rfl, rfl⟩ := view.Head.App.inj (head_unique root other)
    exact ⟨_, _, left, right⟩

def Hit (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat) (x : Nat) (v : View) : Prop :=
  ∃ t, TermAt nodes symbol width v t ∧ x ∈ (t.bind θ).vars

private theorem hit_exact {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat} {x : Nat}
    {v : View} {t : Pat} (term : TermAt nodes symbol width v t) :
    Hit nodes symbol width θ x v ↔ x ∈ (t.bind θ).vars := by
  constructor
  · rintro ⟨other, observed, found⟩
    exact term_unique observed term ▸ found
  · intro found
    exact ⟨t, term, found⟩

private theorem hit_link {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)} {θ : Nat → Pat}
    {x : Nat} {candidate next : View} (model : Model nodes symbol bindings.val.length bindings.val θ)
    (link : Link nodes bindings candidate next) :
    ValidView nodes symbol bindings.val.length next ∧
    (Hit nodes symbol bindings.val.length θ x candidate ↔ Hit nodes symbol bindings.val.length θ x next) := by
  obtain ⟨idx, root, stored⟩ := link
  obtain ⟨t, represented, equal⟩ := model.solves idx.val next (by simp [slot, stored])
  refine ⟨⟨t, represented⟩, ?_⟩
  rw [hit_exact (.var root), hit_exact represented, RwLog.Term.bind_var, equal]

/-- Visits await a check. Each finish marker must have an exact outstanding
    visit above it for any occurrence in its subtree. -/
def Todo (p : View → Prop) (stack : List ScanFrame) : Prop :=
  ∃ v, .Visit v ∈ stack ∧ p v

theorem todo_append (p : View → Prop) (left right : List ScanFrame) :
    Todo p (left ++ right) ↔ Todo p left ∨ Todo p right := by
  simp only [Todo, List.mem_append]
  constructor
  · rintro ⟨v, member | member, hit⟩
    · exact .inl ⟨v, member, hit⟩
    · exact .inr ⟨v, member, hit⟩
  · rintro (⟨v, member, hit⟩ | ⟨v, member, hit⟩)
    · exact ⟨v, .inl member, hit⟩
    · exact ⟨v, .inr member, hit⟩

@[simp] theorem todo_nil (p : View → Prop) : ¬ Todo p [] := by simp [Todo]

@[simp] theorem todo_visit (p : View → Prop) (v : View) : Todo p [.Visit v] ↔ p v := by
  simp [Todo]

@[simp] theorem todo_finish (p : View → Prop) (v : View) : ¬ Todo p [.Finish v] := by
  simp [Todo]

inductive SoundStack (valid p : View → Prop) : List ScanFrame → Prop where
  | nil : SoundStack valid p []
  | visit {v rest} : valid v → SoundStack valid p rest → SoundStack valid p (.Visit v :: rest)
  | finish {v rest} : valid v → (p v → Todo p rest) → SoundStack valid p rest → SoundStack valid p (.Finish v :: rest)

theorem SoundStack.suffix {valid p : View → Prop} {left right : List ScanFrame}
    (h : SoundStack valid p (left ++ right)) : SoundStack valid p right := by
  induction left with
  | nil => exact h
  | cons frame left ih =>
    cases frame
    · cases h with | visit _ h => exact ih h
    · cases h with | finish _ _ h => exact ih h

theorem SoundStack.replace {valid p : View → Prop} {left old new : List ScanFrame}
    (h : SoundStack valid p (left ++ old)) (same : Todo p old ↔ Todo p new)
    (suffixSound : SoundStack valid p new) : SoundStack valid p (left ++ new) := by
  induction left with
  | nil => exact suffixSound
  | cons frame left ih =>
    cases frame
    · cases h with | visit hv hs => exact .visit hv (ih hs)
    · cases h with
      | finish vValid waiting hs =>
        apply SoundStack.finish vValid _ (ih hs)
        intro occurrence
        rw [todo_append] at ⊢
        exact (todo_append _ _ _).mp (waiting occurrence) |>.imp_right same.mp

structure OccursInvariant (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (θ : Nat → Pat)
    (x : Nat) (rhs : Pat) (pending : List ScanFrame) (memo : Set View) : Prop where
  stack : SoundStack (ValidView nodes symbol width) (Hit nodes symbol width θ x) pending
  exactOccurrences : x ∈ (rhs.bind θ).vars ↔ Todo (Hit nodes symbol width θ x) pending
  safe : ∀ v ∈ memo, ValidView nodes symbol width v ∧ ¬ Hit nodes symbol width θ x v

theorem OccursInvariant.singleton {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {x : Nat} {rhs : View} {t : Pat} (represented : TermAt nodes symbol width rhs t) :
    OccursInvariant nodes symbol width θ x t [.Visit rhs] ∅ :=
  ⟨.visit ⟨t, represented⟩ .nil, by simp [hit_exact represented], by simp⟩

theorem OccursInvariant.replace {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {θ : Nat → Pat} {x : Nat} {t : Pat} {memo updated : Set View} {rest old new : List ScanFrame}
    (h : OccursInvariant nodes symbol width θ x t (rest ++ old) memo)
    (same : Todo (Hit nodes symbol width θ x) old ↔ Todo (Hit nodes symbol width θ x) new)
    (tail : SoundStack (ValidView nodes symbol width) (Hit nodes symbol width θ x) new)
    (safe : ∀ v ∈ updated, ValidView nodes symbol width v ∧ ¬ Hit nodes symbol width θ x v) :
    OccursInvariant nodes symbol width θ x t (rest ++ new) updated :=
  ⟨h.stack.replace same tail, by rw [h.exactOccurrences, todo_append, todo_append, same], safe⟩


def ScanAt (nodes : Slice Node) (symbol : Nat → Sym) (θ : Nat → Pat) (before : KernelState)
    (target : Usize) (rhs : View) (t : Pat) (phase : Phase) (after : KernelState) : Prop :=
  after.pending = before.pending ∧ after.occurs.val.length ≤ before.occurs.val.length + 2 ∧
  match phase with
  | .Pending => after.bindings.val = before.bindings.val.set target.val (some rhs) ∧
      after.occurs.val = [] ∧ memoMembers after.memo = ∅ ∧ target.val ∉ (t.bind θ).vars
  | .Occurs index candidate => index = target ∧ candidate = rhs ∧ after.bindings = before.bindings ∧
      OccursInvariant nodes symbol before.bindings.val.length θ target.val t after.occurs.val (memoMembers after.memo)
  | .Done .NoSolution => after.bindings = before.bindings ∧ target.val ∈ (t.bind θ).vars
  | _ => False

theorem scan_occurs_spec
    (nodes : Slice Node) (symbol : Nat → Sym) (θ : Nat → Pat) (before : KernelState)
    (target : Usize) (rhs : View) (t : Pat)
    (model : Model nodes symbol before.bindings.val.length before.bindings.val θ)
    (inside : target.val < before.bindings.val.length)
    (room : before.occurs.val.length + 2 ≤ Usize.max)
    (input : OccursInvariant nodes symbol before.bindings.val.length θ target.val t before.occurs.val
      (memoMembers before.memo)) :
    direct.Kernel.scan_occurs before nodes target rhs ⦃ phase after =>
      ScanAt nodes symbol θ before target rhs t phase after ⦄ := by
  let valid := ValidView nodes symbol before.bindings.val.length
  let hit := Hit nodes symbol before.bindings.val.length θ target.val
  have insertSafe (v : View) (well : valid v) (absent : ¬ hit v) (memo : alloc.vec.Vec View)
      (stored : memoMembers memo ⊆ insert v (memoMembers before.memo)) : ∀ u ∈ memoMembers memo, valid u ∧ ¬hit u := by
    intro u member
    rcases Set.mem_insert_iff.mp (stored member) with rfl | earlier
    · exact ⟨well, absent⟩
    · exact input.safe u earlier
  rw [direct.Kernel.scan_occurs]
  step with take_last_spec _ before.occurs as ⟨item, tail, taken⟩
  cases item with
  | none =>
    obtain ⟨empty, finish⟩ := taken
    have okay : target.val ∉ (t.bind θ).vars := by
      intro used
      have found := input.exactOccurrences.mp used
      exact todo_nil _ (empty ▸ found)
    step with take_last_spec _ before.memo as ⟨removed, memo, evidence⟩
    cases removed with
    | none =>
      have cleared : memoMembers memo = ∅ := by simp [memoMembers, evidence.2]
      simp
      step with alloc.vec.Vec.index_mut_usize_spec before.bindings target inside as ⟨old, write, _, changeCell⟩
      refine ⟨rfl, by simp [finish], ?_, finish, cleared, okay⟩
      rw [changeCell]
      exact alloc.vec.Vec.set_val_eq _ _ _
    | some v =>
      refine (WP.spec_ok _).mpr ⟨rfl, by simp [finish], rfl, rfl, rfl, ?_⟩
      apply OccursInvariant.mk
      · rw [finish]
        exact .nil
      · exact iff_of_false okay (by rw [finish]; exact todo_nil _)
      · intro u member
        apply input.safe u
        change u ∈ before.memo.val
        rw [evidence]
        exact List.mem_append_left _ member
  | some frame =>
    have splitStack : before.occurs.val = tail.val ++ [frame] := taken
    have stackCount : before.occurs.val.length = tail.val.length + 1 := by simp [splitStack]
    have available : tail.val.length + 3 ≤ Usize.max := by omega
    have known : OccursInvariant nodes symbol before.bindings.val.length θ target.val t
        (tail.val ++ [frame]) (memoMembers before.memo) := splitStack ▸ input
    have build (new : List ScanFrame)
        (same : Todo hit [frame] ↔ Todo hit new) (newSound : SoundStack valid hit new)
        (next : alloc.vec.Vec ScanFrame) (placed : next.val = tail.val ++ new)
        (fits : new.length ≤ 3) (memo : alloc.vec.Vec View) (safe : ∀ u ∈ memoMembers memo, valid u ∧ ¬hit u) :
        ScanAt nodes symbol θ before target rhs t (.Occurs target rhs)
          { before with occurs := next, memo } := by
      refine ⟨rfl, ?_, rfl, rfl, rfl, ?_⟩
      · change next.val.length ≤ _
        rw [placed, List.length_append, stackCount]
        omega
      · change OccursInvariant _ _ _ _ _ _ next.val (memoMembers memo)
        rw [placed]
        exact known.replace same newSound safe
    cases frame with
    | Finish candidate =>
      have completed : valid candidate ∧ ¬hit candidate := by
        have pending : SoundStack valid hit [.Finish candidate] := known.stack.suffix
        cases pending with
        | finish well waiting _ => exact ⟨well, fun occurrence => todo_nil _ (waiting occurrence)⟩
      step with remember_spec before.memo candidate as ⟨memo, stored⟩
      exact build [] (by simp) .nil tail (by simp) (by simp) memo (insertSafe candidate completed.1 completed.2 memo stored)
    | Visit candidate =>
      have candidateValid : valid candidate := by
        have pending : SoundStack valid hit [.Visit candidate] := known.stack.suffix
        cases pending with | visit validRoot _ => exact validRoot
      have skip (absent : ¬hit candidate) (memo : alloc.vec.Vec View) (safe : ∀ u ∈ memoMembers memo, valid u ∧ ¬hit u) :
          ScanAt nodes symbol θ before target rhs t (.Occurs target rhs)
            { before with occurs := tail, memo } :=
        build [] (by simp [absent]) .nil tail (by simp) (by simp) memo safe
      step with contains_spec before.memo.deref candidate as ⟨found, inMemo⟩
      cases found with
      | true => exact (WP.spec_ok _).mpr (skip (input.safe candidate (by simpa [memoMembers, alloc.vec.Vec.deref] using inMemo.mp rfl)).2 before.memo input.safe)
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step with hop_spec nodes before.bindings.deref candidate as ⟨answer, observed⟩
        cases answer with
        | Err reason =>
          cases reason with
          | Limit => exact observed.elim
          | Malformed =>
            have invalid : ¬ ∃ head, HeadAt nodes before.bindings.val.length candidate head := by
              simpa only [HopAt, deref_list] using observed
            exact (invalid (valid_head candidateValid)).elim
        | Ok hop =>
          cases hop with
          | Link next =>
            have represented : Model nodes symbol before.bindings.deref.val.length before.bindings.deref.val θ := by
              simpa only [deref_list] using model
            obtain ⟨nextValid, same⟩ := hit_link (x := target.val) represented observed
            rw [deref_list] at nextValid same
            step with alloc.vec.Vec.push_spec tail (.Finish candidate) (by scalar_tac) as ⟨finish, placedFinish⟩
            step with alloc.vec.Vec.push_spec finish (.Visit next) (by simp [placedFinish]; scalar_tac)
              as ⟨stack, placedNext⟩
            have replacement : Todo hit [.Visit candidate] ↔ Todo hit [.Finish candidate, .Visit next] := by
              rw [show [direct.ScanFrame.Finish candidate, .Visit next] = [.Finish candidate] ++ [.Visit next] from rfl]
              simpa only [todo_append, todo_visit, todo_finish, false_or] using same
            exact build _ replacement
              (.finish candidateValid (fun h => (todo_visit _ _).mpr (same.mp h)) (.visit nextValid .nil))
              stack (by rw [placedNext, placedFinish, List.append_assoc]; rfl)
              (by simp) before.memo input.safe
          | Ready head =>
            obtain ⟨root, free⟩ := observed
            rw [deref_list] at root
            cases head with
            | Var found =>
              dsimp only
              have unused : slot before.bindings.val found.val = none := by
                have law : before.bindings.deref.val[found.val]? = some none := free
                simp only [deref_list] at law
                simp [slot, law]
              have same : hit candidate ↔ target.val = found.val := by
                change Hit _ _ _ _ _ candidate ↔ _
                rw [hit_exact (TermAt.var root), RwLog.Term.bind_var, model.identity _ unused]
                simp [RwLog.Term.vars]
              split
              · rename_i reached
                exact (WP.spec_ok _).mpr ⟨rfl, by change tail.val.length ≤ _; omega, rfl,
                  known.exactOccurrences.mpr (todo_append _ _ _ |>.mpr (.inr
                    ((todo_visit _ _).mpr (same.mpr (by scalar_tac)))))⟩
              · rename_i different
                have absent : ¬hit candidate :=
                  fun present => different (UScalar.eq_of_val_eq (same.mp present).symm)
                step with remember_spec before.memo candidate as ⟨memo, stored⟩
                exact skip absent memo (insertSafe candidate candidateValid absent memo stored)
            | Sym code =>
              have absent : ¬hit candidate := by
                change ¬Hit _ _ _ _ _ candidate
                rw [hit_exact (TermAt.sym root)]
                simp [RwLog.Term.vars]
              step with remember_spec before.memo candidate as ⟨memo, stored⟩
              exact skip absent memo (insertSafe candidate candidateValid absent memo stored)
            | App left right =>
              obtain ⟨a, b, leftAt, rightAt⟩ := app_parts root candidateValid
              have parts : hit candidate ↔ hit left ∨ hit right := by
                change Hit _ _ _ _ _ candidate ↔ Hit _ _ _ _ _ left ∨ Hit _ _ _ _ _ right
                rw [hit_exact (TermAt.app root leftAt rightAt), hit_exact leftAt, hit_exact rightAt]
                exact List.mem_append
              step with alloc.vec.Vec.push_spec tail (.Finish candidate) (by scalar_tac)
                as ⟨finish, placedFinish⟩
              step with alloc.vec.Vec.push_spec finish (.Visit right) (by simp [placedFinish]; scalar_tac)
                as ⟨next, placedRight⟩
              step with alloc.vec.Vec.push_spec next (.Visit left)
                (by simp [placedRight, placedFinish]; scalar_tac) as ⟨stack, placedLeft⟩
              have visits : Todo hit [.Visit right, .Visit left] ↔ hit left ∨ hit right := by
                rw [show [direct.ScanFrame.Visit right, .Visit left] = [.Visit right] ++ [.Visit left] from rfl]
                simp only [todo_append, todo_visit, or_comm]
              have replacement : Todo hit [.Visit candidate] ↔
                  Todo hit [.Finish candidate, .Visit right, .Visit left] := by
                rw [show [direct.ScanFrame.Finish candidate, .Visit right, .Visit left] =
                  [.Finish candidate] ++ [.Visit right, .Visit left] from rfl]
                simpa only [todo_append, todo_visit, todo_finish, false_or, visits] using parts
              exact build _ replacement
                (.finish candidateValid (fun h => visits.mpr (parts.mp h)) (.visit ⟨b, rightAt⟩ (.visit ⟨a, leftAt⟩ .nil)))
                stack (by rw [placedLeft, placedRight, placedFinish, List.append_assoc,
                  List.append_assoc]; rfl) (by simp) before.memo input.safe

end RwLogVerified.Runtime.Term
