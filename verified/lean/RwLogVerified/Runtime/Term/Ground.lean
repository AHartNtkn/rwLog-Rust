import RwLogVerified.Runtime.Term.Control

/-! Exact indexed transitions for the engine's shared ground-state cache. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_term RwLog

namespace RwLogVerified.Runtime.Term.Ground

inductive ValueAt (nodes : Slice Node) (atom : Usize → Option Usize) (apply : Usize → Usize → Usize) :
    Usize → Usize → Prop where
  | sym {id symbol state} (read : nodes.val[id.val]? = some (.Sym symbol))
      (visit : atom symbol = some state) : ValueAt nodes atom apply id state
  | app {id left right lhs rhs} (read : nodes.val[id.val]? = some (.App left right))
      (lhsAt : ValueAt nodes atom apply left lhs) (rhsAt : ValueAt nodes atom apply right rhs) :
      ValueAt nodes atom apply id (apply lhs rhs)

def Writes {S : Type} (index : S → Usize → Option Usize) (s : S) (id state : Usize)
    (success : Bool) (after : S) : Prop :=
  ∀ key, index after key = if success && key == id then some state else index s key

structure StorageAt {S : Type} (native : ground.Storage S) (index : S → Usize → Option Usize) : Prop where
  find : ∀ s id, native.find s id ⦃ out => out = index s id ⦄
  record : ∀ s id state, native.record s id state ⦃ (success, after) =>
    Writes index s id state success after ⦄
  pop : ∀ frames, native.pop frames ⦃ (found, after) => Taken frames.val found after.val ⦄
  reserve : ∀ frames, native.reserve_branch frames ⦃ (success, after) =>
    after.val = frames.val ∧ (success = true → frames.val.length + 3 ≤ Usize.max) ⦄

structure MachineAt {M : Type} (native : ground.Transitions M) (machine : M)
    (atom : Usize → Option Usize) (apply : Usize → Usize → Usize) : Prop where
  atom_read : ∀ symbol, native.atom machine symbol ⦃ out => out = atom symbol ⦄
  apply_read : ∀ left right, native.apply machine left right ⦃ out => out = apply left right ⦄

def Aligned (nodes : Slice Node) (frames : List ground.GroundFrame) : Prop :=
  ∀ id left right, .Apply id left right ∈ frames →
    nodes.val[id.val]? = some (.App left right) ∧ left.val < id.val ∧ right.val < id.val

def Sound {S : Type} (nodes : Slice Node) (atom : Usize → Option Usize)
    (apply : Usize → Usize → Usize) (index : S → Usize → Option Usize) (storage : S) : Prop :=
  ∀ id state, index storage id = some state → ValueAt nodes atom apply id state

def Extends {S : Type} (index : S → Usize → Option Usize) (storage updated : S) : Prop :=
  ∀ id state, index storage id = some state → index updated id = some state

def frameTerm : ground.GroundFrame → Usize
  | .Visit id | .Apply id _ _ => id

private def frameWeight : ground.GroundFrame → Nat
  | .Visit id => 3 ^ (id.val + 1)
  | .Apply .. => 1

/-- Visiting an application can expand into two older visits and one
constant-cost apply frame. The weight uses immutable term identifiers. -/
def remainingWork (frames : List ground.GroundFrame) : Nat :=
  (frames.map frameWeight).sum

private theorem work_pop (tail : List ground.GroundFrame) (frame : ground.GroundFrame) :
    remainingWork tail < remainingWork (tail ++ [frame]) := by
  have positive : 0 < frameWeight frame := by cases frame <;> simp [frameWeight]
  simp only [remainingWork, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

private theorem work_expand (tail : List ground.GroundFrame) (id left right : Usize)
    (leftOlder : left.val < id.val) (rightOlder : right.val < id.val) :
    remainingWork (tail ++ [.Apply id left right, .Visit right, .Visit left]) <
      remainingWork (tail ++ [.Visit id]) := by
  have leftWeight : 3 ^ (left.val + 1) ≤ 3 ^ id.val :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have rightWeight : 3 ^ (right.val + 1) ≤ 3 ^ id.val :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have positive : 1 < 3 ^ id.val := by
    calc
      1 < 3 ^ (1 : Nat) := by decide
      _ ≤ 3 ^ id.val := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [remainingWork, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, frameWeight, Nat.pow_succ 3 id.val]
  omega

def Covered {S : Type} (index : S → Usize → Option Usize) (storage : S)
    (frames : List ground.GroundFrame) (id : Usize) : Prop :=
  (∃ state, index storage id = some state) ∨ ∃ frame ∈ frames, frameTerm frame = id

def CoveragePreserved {S : Type} (index : S → Usize → Option Usize)
    (before : List ground.GroundFrame) (storage after : S) (remaining : List ground.GroundFrame) : Prop :=
  ∀ id, Covered index storage before id → Covered index after remaining id

def StepAt {S : Type} (nodes : Slice Node) (atom : Usize → Option Usize)
    (apply : Usize → Usize → Usize) (index : S → Usize → Option Usize)
    (before : List ground.GroundFrame) (storage : S)
    (out : ground.GroundProgress × S × Vec ground.GroundFrame) : Prop :=
  Sound nodes atom apply index out.2.1 ∧ Extends index storage out.2.1 ∧
    Aligned nodes out.2.2.val ∧
    match out.1 with
    | .Done => before = [] ∧ out.2.2.val = []
    | .Open => ∃ id slot, before = out.2.2.val ++ [.Visit id] ∧ nodes.val[id.val]? = some (.Var slot)
    | .Pending => CoveragePreserved index before storage out.2.1 out.2.2.val ∧
      remainingWork out.2.2.val < remainingWork before
    | .Invalid | .Capacity => True

private theorem aligned_tail {nodes : Slice Node} {before after : List ground.GroundFrame} {top : ground.GroundFrame}
    (aligned : Aligned nodes before) (taken : before = after ++ [top]) : Aligned nodes after := by
  intro id left right inside
  apply aligned id left right
  rw [taken]
  exact List.mem_append_left _ inside

private theorem aligned_expand {nodes : Slice Node} {frames : List ground.GroundFrame} {id left right : Usize}
    (aligned : Aligned nodes frames) (read : nodes.val[id.val]? = some (.App left right))
    (leftOlder : left.val < id.val) (rightOlder : right.val < id.val) :
    Aligned nodes (frames ++ [.Apply id left right, .Visit right, .Visit left]) := by
  intro term lhs rhs inside
  rcases List.mem_append.mp inside with previous | added
  · exact aligned _ _ _ previous
  · have same : term = id ∧ lhs = left ∧ rhs = right := by simpa using added
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact ⟨read, leftOlder, rightOlder⟩

private theorem write_sound {S : Type} {nodes : Slice Node} {atom : Usize → Option Usize}
    {apply : Usize → Usize → Usize} {index : S → Usize → Option Usize}
    {storage after : S} {id state : Usize} {success : Bool}
    (sound : Sound nodes atom apply index storage) (miss : index storage id = none)
    (value : ValueAt nodes atom apply id state) (written : Writes index storage id state success after) :
    Sound nodes atom apply index after ∧ Extends index storage after := by
  constructor
  · intro term result read
    rw [written] at read
    split at read
    · rename_i hit
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
      obtain rfl := Option.some.inj read
      simpa only [same] using value
    · exact sound term result read
  · intro term result read
    rw [written]
    split
    · rename_i hit
      have same := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2
      simp [same, miss] at read
    · exact read

private theorem carry {S : Type} {index : S → Usize → Option Usize} {storage after : S}
    {before tail remaining : List ground.GroundFrame} {top : ground.GroundFrame}
    (taken : before = tail ++ [top]) (preserved : Extends index storage after)
    (retained : ∀ frame ∈ tail, frame ∈ remaining)
    (covered : Covered index after remaining (frameTerm top)) :
    CoveragePreserved index before storage after remaining := by
  intro id prior
  rcases prior with ⟨state, known⟩ | ⟨frame, member, sameTerm⟩
  · exact .inl ⟨state, preserved id state known⟩
  · rw [taken, List.mem_append, List.mem_singleton] at member
    rcases member with below | rfl
    · exact .inr ⟨frame, retained frame below, sameTerm⟩
    · exact sameTerm ▸ covered

private theorem record_spec {S : Type} {native : ground.Storage S} {index : S → Usize → Option Usize}
    (laws : StorageAt native index) {nodes : Slice Node} {atom : Usize → Option Usize}
    {apply : Usize → Usize → Usize} {storage : S} {id state : Usize}
    (sound : Sound nodes atom apply index storage) (miss : index storage id = none)
    (exactState : ValueAt nodes atom apply id state) (before : List ground.GroundFrame)
    (tail : Vec ground.GroundFrame) (aligned : Aligned nodes tail.val) (top : ground.GroundFrame)
    (taken : before = tail.val ++ [top]) (exactId : frameTerm top = id) :
    (do
      let (added, after) ← native.record storage id state
      if added then ok (ground.GroundProgress.Pending, after, tail)
      else ok (ground.GroundProgress.Capacity, after, tail)) ⦃ out =>
        StepAt nodes atom apply index before storage out ⦄ := by
  step with laws.record storage id state as ⟨added, after, changed⟩
  obtain ⟨faithful, preserved⟩ := write_sound sound miss exactState changed
  split
  · rename_i success
    refine (WP.spec_ok _).mpr ⟨faithful, preserved, aligned,
      carry taken preserved (fun _ member => member) ?_, taken ▸ work_pop tail.val top⟩
    apply Or.inl
    exact ⟨state, by rw [exactId, changed]; simp [success]⟩
  · exact (WP.spec_ok _).mpr ⟨faithful, preserved, aligned, trivial⟩

theorem step_spec {S M : Type} (native : ground.Storage S) (machineImpl : ground.Transitions M)
    (nodes : Slice Node) (machine : M) (storage : S) (frames : Vec ground.GroundFrame)
    (atom : Usize → Option Usize) (apply : Usize → Usize → Usize)
    (index : S → Usize → Option Usize) (storageAt : StorageAt native index)
    (machineAt : MachineAt machineImpl machine atom apply)
    (sound : Sound nodes atom apply index storage) (aligned : Aligned nodes frames.val) :
    ground.step machineImpl native nodes machine storage frames ⦃ out =>
      StepAt nodes atom apply index frames.val storage out ⦄ := by
  unfold ground.step
  step with storageAt.pop frames as ⟨found, tail, taken⟩
  have unchanged : Extends index storage storage := fun _ _ prior => prior
  cases found with
  | none =>
    exact (WP.spec_ok _).mpr ⟨sound, unchanged, by rw [taken.2]; simp [Aligned], taken⟩
  | some frame =>
    have lower := aligned_tail aligned taken
    cases frame with
    | Visit id =>
      simp only [Std.bind_ok]
      step with storageAt.find storage id as ⟨cached, readCache⟩
      cases cached with
      | some state =>
        exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower,
          carry taken unchanged (fun _ member => member) (.inl ⟨state, readCache.symm⟩),
          taken ▸ work_pop _ _⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false, slice_get_list, Std.bind_ok]
        cases read : nodes.val[id.val]? with
        | none => exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, trivial⟩
        | some node =>
          cases node with
          | Var slot =>
            exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, id, slot, taken, read⟩
          | Sym symbol =>
            step with machineAt.atom_read symbol as ⟨observed, fromMachine⟩
            cases observed with
            | none => exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, trivial⟩
            | some state =>
              exact record_spec storageAt sound readCache.symm (.sym read fromMachine.symm) frames.val tail lower (.Visit id) taken rfl
          | App left right =>
            dsimp only
            split
            · rename_i olderLeft
              split
              · rename_i olderRight
                step with storageAt.reserve tail as ⟨reserved, afterReserve, same, room⟩
                split
                · rename_i success
                  have capacity := room success
                  have firstRoom : afterReserve.val.length < Usize.max := by rw [same]; omega
                  step with Vec.push_spec afterReserve (.Apply id left right) firstRoom as ⟨first, addedFirst⟩
                  have secondRoom : first.val.length < Usize.max := by simp [addedFirst, same]; omega
                  step with Vec.push_spec first (.Visit right) secondRoom as ⟨second, addedSecond⟩
                  have thirdRoom : second.val.length < Usize.max := by simp [addedSecond, addedFirst, same]; omega
                  step with Vec.push_spec second (.Visit left) thirdRoom as ⟨third, addedThird⟩
                  have layout : third.val = tail.val ++ [.Apply id left right, .Visit right, .Visit left] := by
                    rw [addedThird, addedSecond, addedFirst, same]
                    simp only [List.append_assoc, List.cons_append, List.nil_append]
                  refine ⟨sound, unchanged, by rw [layout]; exact aligned_expand lower read olderLeft olderRight, ?_⟩
                  change CoveragePreserved index frames.val storage storage third.val ∧
                    remainingWork third.val < remainingWork frames.val
                  rw [layout]
                  exact ⟨carry taken unchanged (fun _ member => List.mem_append_left _ member)
                    (.inr ⟨.Apply id left right, List.mem_append_right _ (by simp), rfl⟩),
                    taken ▸ work_expand _ _ _ _ olderLeft olderRight⟩
                · exact (WP.spec_ok _).mpr ⟨sound, unchanged, by rwa [same], trivial⟩
              · exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, trivial⟩
            · exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, trivial⟩
    | Apply id left right =>
      simp only [Std.bind_ok]
      step with storageAt.find storage id as ⟨cached, readCache⟩
      cases cached with
      | some state =>
        exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower,
          carry taken unchanged (fun _ member => member) (.inl ⟨state, readCache.symm⟩),
          taken ▸ work_pop _ _⟩
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        step with storageAt.find storage left as ⟨lhs, readLeft⟩
        step with storageAt.find storage right as ⟨rhs, readRight⟩
        cases lhs with
        | none => exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, trivial⟩
        | some leftState =>
          cases rhs with
          | none => exact (WP.spec_ok _).mpr ⟨sound, unchanged, lower, trivial⟩
          | some rightState =>
            step with machineAt.apply_read leftState rightState as ⟨state, computed⟩
            have node := (aligned id left right (by rw [taken]; simp)).1
            have exactState := ValueAt.app node (sound left leftState readLeft.symm)
              (sound right rightState readRight.symm)
            rw [computed]
            exact record_spec storageAt sound readCache.symm exactState frames.val tail lower
              (.Apply id left right) taken rfl

/-- Interleaving a row check with arena appends preserves every memoized
value as long as previously read descriptors remain immutable. -/
theorem ValueAt.extend {nodes later : Slice Node} {atom : Usize → Option Usize}
    {apply : Usize → Usize → Usize} {id state : Usize}
    (previous : ValueAt nodes atom apply id state)
    (retained : ∀ (i : Nat) node, nodes.val[i]? = some node → later.val[i]? = some node) :
    ValueAt later atom apply id state := by
  induction previous with
  | sym read visit => exact .sym (retained _ _ read) visit
  | app read _ _ lhs rhs => exact .app (retained _ _ read) lhs rhs

/-- An indexed state denotes the finite ground term an arena reader would see. -/
theorem ValueAt.decoded {nodes : Slice Node} {atom : Usize → Option Usize}
    {apply : Usize → Usize → Usize} {id state : Usize}
    (cached : ValueAt nodes atom apply id state) (symbol : Nat → Sym) (width : Nat)
    (old : ∀ id left right : Usize, nodes.val[id.val]? = some (.App left right) →
      left.val < id.val ∧ right.val < id.val)
    (run : GTerm → Usize)
    (runSym : ∀ code state, atom code = some state → run (.sym (symbol code.val)) = state)
    (runApp : ∀ lhs rhs, run (.app lhs rhs) = apply (run lhs) (run rhs)) :
    ∃ t : GTerm, TermAt nodes symbol width ⟨id, 0#usize⟩ (t.rename Empty.elim) ∧ run t = state := by
  induction cached with
  | sym read visit => exact ⟨.sym _, .sym read, runSym _ _ visit⟩
  | @app id left right lhs rhs read _ _ ihLeft ihRight =>
    obtain ⟨leftTerm, leftRead, leftValue⟩ := ihLeft
    obtain ⟨rightTerm, rightRead, rightValue⟩ := ihRight
    obtain ⟨leftOld, rightOld⟩ := old id left right read
    refine ⟨.app leftTerm rightTerm, ?_, by rw [runApp, leftValue, rightValue]⟩
    exact TermAt.app (left := ⟨left, 0#usize⟩) (right := ⟨right, 0#usize⟩)
      ⟨read, rfl, rfl, leftOld, rightOld⟩ leftRead rightRead

/-- An exhausted stack has computed a sound state for each required root.
The coverage invariant starts with a visit per root and survives suspension. -/
theorem step_covered_roots {S M : Type} (native : ground.Storage S) (machineImpl : ground.Transitions M)
    (nodes : Slice Node) (machine : M) (storage : S) (frames : Vec ground.GroundFrame)
    (atom : Usize → Option Usize) (apply : Usize → Usize → Usize)
    (index : S → Usize → Option Usize) (storageAt : StorageAt native index)
    (machineAt : MachineAt machineImpl machine atom apply)
    (sound : Sound nodes atom apply index storage) (aligned : Aligned nodes frames.val)
    (roots : Set Usize) (covered : ∀ id ∈ roots, Covered index storage frames.val id) :
    ground.step machineImpl native nodes machine storage frames ⦃ out =>
      StepAt nodes atom apply index frames.val storage out ∧
      (match out.1 with
      | .Done => ∀ id ∈ roots, ∃ state, index out.2.1 id = some state ∧ ValueAt nodes atom apply id state
      | .Pending => ∀ id ∈ roots, Covered index out.2.1 out.2.2.val id
      | _ => True) ⦄ := by
  refine WP.spec_mono (step_spec native machineImpl nodes machine storage frames atom apply index
    storageAt machineAt sound aligned) ?_
  rintro ⟨result, updated, remaining⟩ exactly
  refine ⟨exactly, ?_⟩
  cases result with
  | Done =>
    intro id required
    have empty : frames.val = [] := exactly.2.2.2.1
    have known := covered id required
    rw [empty] at known
    rcases known with ⟨state, cached⟩ | ⟨_, impossible, _⟩
    · have retained := exactly.2.1 id state cached
      exact ⟨state, retained, exactly.1 id state retained⟩
    · cases impossible
  | Pending =>
    exact fun id required => exactly.2.2.2.1 id (covered id required)
  | _ => trivial

end RwLogVerified.Runtime.Term.Ground
