import RwLogAnswers.ExpansionRank

/-! Credit accounting for a postorder, memoized occurs traversal. Child
edges strictly decrease the view rank. An in-progress ancestor cannot be
visited again, so only the first expansion of a distinct view creates work. -/

namespace RwLogAnswers.OccursBudget

variable {Key : Type}

structure Cursor (Key : Type) where
  todo : List Key
  ancestors : List (Key × List Key)
  remembered : Finset Key

def Scoped (rank : Key → Nat) (todo : List Key) : List (Key × List Key) → Prop
  | [] => True
  | (key, siblings) :: ancestors =>
    (∀ child ∈ todo, rank child < rank key) ∧ Scoped rank (key :: siblings) ancestors

theorem Scoped.below {rank : Key → Nat} {todo : List Key} {ancestors : List (Key × List Key)}
    (validRank : Scoped rank todo ancestors) {child : Key} (queued : child ∈ todo)
    {frame : Key × List Key} (active : frame ∈ ancestors) : rank child < rank frame.1 := by
  induction ancestors generalizing todo child with
  | nil => simp at active
  | cons first ancestors ih =>
    rcases first with ⟨key, siblings⟩
    have parent := validRank.1 child queued
    rcases List.mem_cons.mp active with rfl | deeper
    · exact parent
    · exact parent.trans (ih validRank.2 (List.mem_cons_self ..) deeper)

theorem Scoped.drop {rank : Key → Nat} {todo : List Key} {ancestors : List (Key × List Key)}
    {key : Key} (validRank : Scoped rank (key :: todo) ancestors) : Scoped rank todo ancestors := by
  cases ancestors with
  | nil => trivial
  | cons frame ancestors =>
    rcases frame with ⟨frame, siblings⟩
    exact ⟨fun child seen => validRank.1 child (List.mem_cons_of_mem _ seen), validRank.2⟩

variable [DecidableEq Key]

def Cursor.root (key : Key) : Cursor Key := ⟨[key], [], ∅⟩

def Cursor.opened (cursor : Cursor Key) : Finset Key :=
  cursor.remembered ∪ (cursor.ancestors.map Prod.fst).toFinset

def Cursor.tasks (cursor : Cursor Key) : Nat :=
  cursor.todo.length + (cursor.ancestors.map fun frame => frame.2.length + 1).sum

/-- The four successful native transitions, viewed as postorder frames.
A failed target visit may consume one outstanding Visit and stop. -/
inductive Visit (allowed : Finset Key) (rank : Key → Nat) : Cursor Key → Cursor Key → Prop where
  | hit {key : Key} {todo : List Key} {ancestors : List (Key × List Key)} {memo : Finset Key} :
      key ∈ memo → Visit allowed rank ⟨key :: todo, ancestors, memo⟩ ⟨todo, ancestors, memo⟩
  | leaf {key : Key} {todo : List Key} {ancestors : List (Key × List Key)} {memo : Finset Key} :
      key ∈ allowed → key ∉ memo →
      Visit allowed rank ⟨key :: todo, ancestors, memo⟩ ⟨todo, ancestors, insert key memo⟩
  | enter {key : Key} {todo children : List Key} {ancestors : List (Key × List Key)} {memo : Finset Key} :
      key ∈ allowed → key ∉ memo → children.length ≤ 2 →
      (∀ child ∈ children, rank child < rank key) →
      Visit allowed rank ⟨key :: todo, ancestors, memo⟩ ⟨children, (key, todo) :: ancestors, memo⟩
  | finish {key : Key} {todo : List Key} {ancestors : List (Key × List Key)} {memo : Finset Key} :
      Visit allowed rank ⟨[], (key, todo) :: ancestors, memo⟩ ⟨todo, ancestors, insert key memo⟩

theorem Visit.scope {allowed : Finset Key} {rank : Key → Nat} {prior next : Cursor Key}
    (step : Visit allowed rank prior next) (earlier : Scoped rank prior.todo prior.ancestors) :
    Scoped rank next.todo next.ancestors := by
  cases step with
  | hit _ => exact earlier.drop
  | leaf _ _ => exact earlier.drop
  | enter _ _ _ desc => exact ⟨desc, earlier⟩
  | finish => exact earlier.2.drop

private theorem unopened {rank : Key → Nat} {key : Key} {todo : List Key}
    {ancestors : List (Key × List Key)} {memo : Finset Key}
    (scope : Scoped rank (key :: todo) ancestors) (miss : key ∉ memo) :
    key ∉ (Cursor.mk (key :: todo) ancestors memo).opened := by
  simp only [Cursor.opened, Finset.mem_union, List.mem_toFinset, not_or]
  refine ⟨miss, ?_⟩
  rintro mapped
  obtain ⟨frame, active, same⟩ := List.mem_map.mp mapped
  have less := scope.below (List.mem_cons_self ..) active
  exact (Nat.lt_irrefl _) (same ▸ less)

theorem Visit.account {allowed : Finset Key} {rank : Key → Nat} {prior next : Cursor Key}
    (step : Visit allowed rank prior next) (scope : Scoped rank prior.todo prior.ancestors)
    (bounded : prior.opened ⊆ allowed) :
    next.opened ⊆ allowed ∧
      next.tasks + 1 + 3 * prior.opened.card ≤ prior.tasks + 3 * next.opened.card := by
  cases step with
  | @hit key todo ancestors memo found =>
    refine ⟨bounded, ?_⟩
    simp only [Cursor.tasks, Cursor.opened, List.length_cons]
    omega
  | @leaf key todo ancestors memo admitted miss =>
    have absent := unopened scope miss
    have opened :
        (Cursor.mk todo ancestors (insert key memo)).opened =
          insert key (Cursor.mk (key :: todo) ancestors memo).opened := by
      simp [Cursor.opened, Finset.insert_union]
    rw [opened, Finset.card_insert_of_notMem absent]
    refine ⟨Finset.insert_subset admitted bounded, ?_⟩
    simp only [Cursor.tasks, List.length_cons]
    omega
  | @enter key todo children ancestors memo admitted miss shape earlier =>
    have absent := unopened scope miss
    have opened :
        (Cursor.mk children ((key, todo) :: ancestors) memo).opened =
          insert key (Cursor.mk (key :: todo) ancestors memo).opened := by
      simp [Cursor.opened, Finset.union_insert]
    rw [opened, Finset.card_insert_of_notMem absent]
    refine ⟨Finset.insert_subset admitted bounded, ?_⟩
    simp only [Cursor.tasks, List.length_cons, List.map_cons, List.sum_cons]
    omega
  | @finish key todo ancestors memo =>
    have opened :
        (Cursor.mk todo ancestors (insert key memo)).opened =
          (Cursor.mk [] ((key, todo) :: ancestors) memo).opened := by
      simp [Cursor.opened, Finset.insert_union, Finset.union_insert]
    rw [opened]
    refine ⟨bounded, ?_⟩
    simp only [Cursor.tasks, List.length_nil, List.map_cons, List.sum_cons]
    omega

inductive Visits (allowed : Finset Key) (rank : Key → Nat) : Cursor Key → Nat → Cursor Key → Prop where
  | none (state : Cursor Key) : Visits allowed rank state 0 state
  | next {start prior after : Cursor Key} {spent : Nat} :
      Visits allowed rank start spent prior → Visit allowed rank prior after →
      Visits allowed rank start (spent + 1) after

theorem Visits.account {allowed : Finset Key} {rank : Key → Nat} {start next : Cursor Key}
    {spent : Nat} (trace : Visits allowed rank start spent next)
    (scope : Scoped rank start.todo start.ancestors) (bounded : start.opened ⊆ allowed) :
    Scoped rank next.todo next.ancestors ∧ next.opened ⊆ allowed ∧
      spent + next.tasks + 3 * start.opened.card ≤ start.tasks + 3 * next.opened.card := by
  induction trace with
  | none => exact ⟨scope, bounded, by omega⟩
  | next _ step ih =>
    obtain ⟨validRank, previous, paid⟩ := ih
    obtain ⟨nextBound, used⟩ := step.account validRank previous
    exact ⟨step.scope validRank, nextBound, by omega⟩

/-- The number of completed scan credits plus queued Visit and Finish
credits is bounded by the number of distinct captured view keys. -/
theorem visit_bound {allowed : Finset Key} {rank : Key → Nat} {key : Key}
    {next : Cursor Key} {spent : Nat} (trace : Visits allowed rank (Cursor.root key) spent next) :
    spent + next.tasks ≤ 1 + 3 * allowed.card := by
  have empty : (Cursor.root key).opened = ∅ := by simp [Cursor.root, Cursor.opened]
  obtain ⟨_, used, credits⟩ := trace.account trivial (by rw [empty]; exact Finset.empty_subset _)
  have distinct := Finset.card_le_card used
  have rootTasks : (Cursor.root key).tasks = 1 := rfl
  rw [empty, Finset.card_empty, rootTasks] at credits
  omega

/-- Each stored view is removed once after the scan. Including the final
empty-stack check and binding write gives this bound for a successful
occurs phase, independent of repeated paths through a shared DAG. -/
theorem scan_and_drain_bound {allowed : Finset Key} {rank : Key → Nat} {key : Key}
    {next : Cursor Key} {spent drained : Nat} (trace : Visits allowed rank (Cursor.root key) spent next)
    (removed : drained ≤ next.remembered.card) : spent + drained + 1 ≤ 2 + 4 * allowed.card := by
  have empty : (Cursor.root key).opened = ∅ := by simp [Cursor.root, Cursor.opened]
  have ⟨_, covered, _⟩ := trace.account trivial (by rw [empty]; exact Finset.empty_subset _)
  have hits : next.remembered ⊆ allowed := (Finset.subset_union_left.trans covered)
  have known := Finset.card_le_card hits
  have visits := visit_bound trace
  omega

end RwLogAnswers.OccursBudget
