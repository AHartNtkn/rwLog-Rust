import RwLogAnswers.OccursFrame

/-! Bounded service for the extracted memoized occurs phase under a
captured finite set of scoped arena handles. -/

namespace RwLogAnswers.OccursBudget

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

noncomputable section

local instance : DecidableEq View := Classical.decEq _

def VisitKeys (allowed : Finset View) (stack : List ScanFrame) : Prop :=
  ∀ v, (.Visit v : ScanFrame) ∈ stack → v ∈ allowed

structure CapturedViews (nodes : Slice Node) (env : Slice (Option View)) (symbol : Nat → Sym)
    (allowed : Finset View) (rank : View → Nat) : Prop where
  ranked : ∀ v ∈ allowed, ViewRank nodes symbol env v (rank v)
  hop : ∀ key next, key ∈ allowed → Link nodes env key next → next ∈ allowed
  child : ∀ key left right, key ∈ allowed → HeadAt nodes env.val.length key (.App left right) →
    left ∈ allowed ∧ right ∈ allowed

private theorem only_prior {prior extra : List ScanFrame} {allowed : Finset View}
    (known : VisitKeys allowed (prior ++ extra)) : VisitKeys allowed prior :=
  fun v seen => known v (List.mem_append_left _ seen)

theorem ScanReceipt.keys {nodes : Slice Node} {env : Slice (Option View)} {symbol : Nat → Sym}
    {target : Usize} {rhs : View} {stack updated : List ScanFrame} {memo changed : Set View} {phase : Phase}
    {allowed : Finset View} {rank : View → Nat} (receipt : ScanReceipt nodes env target rhs stack memo phase updated changed)
    (captured : CapturedViews nodes env symbol allowed rank) (known : VisitKeys allowed stack) :
    VisitKeys allowed updated := by
  cases receipt with
  | hit _ | leaf _ | finish | refute => exact only_prior known
  | erase _ | commit => intro v seen; simp at seen
  | @link tail _ key next _ edge =>
    have member : next ∈ allowed := captured.hop key next (known key (by simp)) edge
    intro v seen
    rcases List.mem_append.mp seen with prior | added
    · exact only_prior known v prior
    · have same : v = next := by simpa using added
      exact same ▸ member
  | @application tail _ key left right _ head =>
    obtain ⟨admittedL, admittedR⟩ := captured.child key left right (known key (by simp)) head
    intro v seen
    rcases List.mem_append.mp seen with prior | added
    · exact only_prior known v prior
    · have sides : v = right ∨ v = left := by simpa using added
      rcases sides with rfl | rfl
      · exact admittedR
      · exact admittedL

structure Credit (allowed : Finset View) (rank : View → Nat) (root : View)
    (current : Cursor View) (used : Nat) : Prop where
  retained : ∃ (scan : Cursor View) (visited erased : Nat),
    Visits allowed rank (Cursor.root root) visited scan ∧ used = visited + erased ∧
    current.todo = scan.todo ∧ current.ancestors = scan.ancestors ∧
    current.remembered ⊆ scan.remembered ∧ current.remembered.card + erased = scan.remembered.card ∧
    (0 < erased → current.todo = [] ∧ current.ancestors = [])

theorem Credit.init (allowed : Finset View) (rank : View → Nat) (root : View) :
    Credit allowed rank root (Cursor.root root) 0 :=
  ⟨⟨_, 0, 0, .none _, rfl, rfl, rfl, Finset.Subset.rfl, rfl, by omega⟩⟩

theorem Credit.step {allowed : Finset View} {rank : View → Nat} {root : View}
    {prior next : Cursor View} {used : Nat} (known : Credit allowed rank root prior used)
    (edge : CursorStep allowed rank prior next) : Credit allowed rank root next (used + 1) := by
  obtain ⟨scan, visited, erased, walked, spent, todo, ancestors, memo, count, draining⟩ := known.retained
  cases edge with
  | process progress =>
    have zero : erased = 0 := by
      by_contra nonzero
      have empty := draining (by omega)
      cases progress <;> simp at empty
    have sameMemo : prior.remembered = scan.remembered :=
      Finset.eq_of_subset_of_card_le memo (by omega)
    have same : prior = scan := by cases prior; cases scan; simp_all
    subst scan
    exact ⟨⟨next, visited + 1, 0, .next walked progress, by omega, rfl, rfl,
      Finset.Subset.rfl, rfl, by omega⟩⟩
  | @drain remembered key member =>
    have fewer := Finset.card_erase_of_mem member
    refine ⟨⟨scan, visited, erased + 1, walked, by omega, todo, ancestors,
      (Finset.erase_subset _ _).trans memo, ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
    have positive := Finset.card_pos.mpr ⟨key, member⟩
    change (remembered.erase key).card + (erased + 1) = scan.remembered.card
    change remembered.card + erased = scan.remembered.card at count
    omega

theorem Credit.bound {allowed : Finset View} {rank : View → Nat} {root : View}
    {current : Cursor View} {used : Nat} (known : Credit allowed rank root current used) :
    used + current.tasks ≤ 1 + 4 * allowed.card := by
  obtain ⟨scan, visited, erased, walked, spent, todo, ancestors, memo, count, draining⟩ := known.retained
  have visit := visit_bound walked
  have total := scan_and_drain_bound walked (drained := erased) (by omega)
  by_cases drain : erased = 0
  · have sameTasks : current.tasks = scan.tasks := by simp [Cursor.tasks, todo, ancestors]
    omega
  · obtain ⟨noTodo, noParents⟩ := draining (by omega)
    have zeroTasks : current.tasks = 0 := by simp [Cursor.tasks, noTodo, noParents]
    omega

inductive PendingScan (nodes : Slice Node) (env : Slice (Option View)) (target : Usize) (rhs : View) :
    Nat → List ScanFrame → Set View → Prop where
  | start : PendingScan nodes env target rhs 0 [.Visit rhs] ∅
  | next {before after : List ScanFrame} {memo changed : Set View} {used : Nat} :
      PendingScan nodes env target rhs used before memo →
      ScanReceipt nodes env target rhs before memo (.Occurs target rhs) after changed →
      PendingScan nodes env target rhs (used + 1) after changed

theorem PendingScan.account {nodes : Slice Node} {env : Slice (Option View)} {target : Usize} {rhs : View}
    {symbol : Nat → Sym} {allowed : Finset View} {rank : View → Nat}
    (captured : CapturedViews nodes env symbol allowed rank) (seeded : rhs ∈ allowed)
    {used : Nat} {stack : List ScanFrame} {memo : Set View}
    (served : PendingScan nodes env target rhs used stack memo) :
    VisitKeys allowed stack ∧ ∃ current, CursorAt stack memo current ∧ Credit allowed rank rhs current used := by
  induction served with
  | start =>
    refine ⟨?_, Cursor.root rhs, ⟨rfl, by simp [Cursor.root]⟩, Credit.init allowed rank rhs⟩
    intro v seen
    obtain rfl := unify.ScanFrame.Visit.inj (List.mem_singleton.mp seen)
    exact seeded
  | next _ receipt ih =>
    obtain ⟨permitted, prior, known, progress⟩ := ih
    obtain ⟨next, refined, step⟩ := receipt.charge captured.ranked captured.hop captured.child permitted known
    exact ⟨receipt.keys captured permitted, next, refined, progress.step step⟩

theorem PendingScan.bound {nodes : Slice Node} {env : Slice (Option View)} {target : Usize} {rhs : View}
    {symbol : Nat → Sym} {allowed : Finset View} {rank : View → Nat}
    (captured : CapturedViews nodes env symbol allowed rank) (seeded : rhs ∈ allowed)
    {used : Nat} {stack : List ScanFrame} {memo : Set View}
    (served : PendingScan nodes env target rhs used stack memo) : used ≤ 1 + 4 * allowed.card := by
  obtain ⟨_, current, _, accounted⟩ := served.account captured seeded
  have upper := accounted.bound
  omega

theorem ScanReceipt.outcome {nodes : Slice Node} {env : Slice (Option View)}
    {target : Usize} {rhs : View} {stack updated : List ScanFrame} {memo changed : Set View} {phase : Phase}
    (receipt : ScanReceipt nodes env target rhs stack memo phase updated changed) :
    phase = .Pending ∨ phase = .Done .NoSolution ∨ phase = .Occurs target rhs := by
  cases receipt <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

end

end RwLogAnswers.OccursBudget
