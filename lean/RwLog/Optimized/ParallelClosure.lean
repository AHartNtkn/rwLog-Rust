import RwLog.Optimized.Table

/-!
# Publication with in-flight discoveries

Independent workers can expand known facts and deliver discovered facts in
any order. Expansion records its outgoing consequences before retiring its
work item. A consequence remains in flight until one delivery publishes it.
Completion requires both kinds of work to be drained.
-/

namespace RwLog.Optimized.ParallelClosure

variable {Fact : Type} [DecidableEq Fact]

structure State (Fact : Type) where
  known : Finset Fact
  expanded : Finset Fact
  inFlight : Finset Fact

def initial (seed : Finset Fact) : State Fact := ⟨seed, ∅, ∅⟩

def State.pending (state : State Fact) : Finset Fact := state.known \ state.expanded

def State.complete (state : State Fact) : Bool :=
  decide (state.pending = ∅) && decide (state.inFlight = ∅)

inductive Action (Fact : Type) where
  | expand (fact : Fact)
  | deliver (fact : Fact)

def advance (next : Fact → Finset Fact) (state : State Fact) : Action Fact → Option (State Fact)
  | .expand fact =>
    if fact ∈ state.pending then
      some ⟨state.known, insert fact state.expanded, state.inFlight ∪ (next fact \ state.known)⟩
    else none
  | .deliver fact =>
    if fact ∈ state.inFlight then
      some ⟨insert fact state.known, state.expanded, state.inFlight.erase fact⟩
    else none

structure Invariant (next : Fact → Finset Fact) (seed : Finset Fact) (state : State Fact) : Prop where
  seeded : seed ⊆ state.known
  expanded_known : state.expanded ⊆ state.known
  inFlight_unpublished : Disjoint state.known state.inFlight
  covered : ∀ f ∈ state.expanded, next f ⊆ state.known ∪ state.inFlight
  justified : ∀ f ∈ state.known ∪ state.inFlight, SemiNaive.Reach next seed f

theorem initial_invariant (next : Fact → Finset Fact) (seed : Finset Fact) :
    Invariant next seed (initial seed) := by
  refine ⟨le_rfl, Finset.empty_subset _, by simp [initial], ?_, ?_⟩
  · intro fact hf
    simp [initial] at hf
  · intro fact hf
    apply SemiNaive.Reach.seed
    simpa [initial] using hf

private theorem expand_invariant {next : Fact → Finset Fact} {seed : Finset Fact}
    {state : State Fact} (h : Invariant next seed state) {fact : Fact}
    (hf : fact ∈ state.pending) :
    Invariant next seed
      (⟨state.known, insert fact state.expanded, state.inFlight ∪ (next fact \ state.known)⟩) := by
  have hk : fact ∈ state.known := (Finset.mem_sdiff.mp hf).1
  refine ⟨h.seeded, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hk
    · exact h.expanded_known hg
  · apply Finset.disjoint_left.mpr
    intro g hg hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.disjoint_left.mp h.inFlight_unpublished hg hp
    · exact (Finset.mem_sdiff.mp hp).2 hg
  · intro g hg other ho
    rcases Finset.mem_insert.mp hg with rfl | hg
    · by_cases hm : other ∈ state.known
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ho, hm⟩))
    · rcases Finset.mem_union.mp (h.covered g hg ho) with hknown | hflight
      · exact Finset.mem_union_left _ hknown
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hflight)
  · intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · exact h.justified g (Finset.mem_union_left _ hg)
    · rcases Finset.mem_union.mp hg with hflight | hnew
      · exact h.justified g (Finset.mem_union_right _ hflight)
      · exact .step (h.justified fact (Finset.mem_union_left _ hk)) (Finset.mem_sdiff.mp hnew).1

private theorem deliver_invariant {next : Fact → Finset Fact} {seed : Finset Fact}
    {state : State Fact} (h : Invariant next seed state) {fact : Fact}
    (hf : fact ∈ state.inFlight) :
    Invariant next seed (⟨insert fact state.known, state.expanded, state.inFlight.erase fact⟩) := by
  have hsame : insert fact state.known ∪ state.inFlight.erase fact = state.known ∪ state.inFlight := by
    ext g
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases he : g = fact
    · subst g
      simp [hf]
    · simp [he]
  refine ⟨h.seeded.trans (Finset.subset_insert _ _), h.expanded_known.trans (Finset.subset_insert _ _),
    ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro g hg hflight
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact (Finset.mem_erase.mp hflight).1 rfl
    · exact Finset.disjoint_left.mp h.inFlight_unpublished hg (Finset.mem_erase.mp hflight).2
  · intro g hg
    change next g ⊆ insert fact state.known ∪ state.inFlight.erase fact
    rw [hsame]
    exact h.covered g hg
  · intro g hg
    change g ∈ insert fact state.known ∪ state.inFlight.erase fact at hg
    rw [hsame] at hg
    exact h.justified g hg

theorem advance_invariant {next : Fact → Finset Fact} {seed : Finset Fact}
    {state after : State Fact} (h : Invariant next seed state) {action : Action Fact}
    (hs : advance next state action = some after) : Invariant next seed after := by
  cases action with
  | expand f =>
    by_cases hf : f ∈ state.pending
    · simp only [advance, ite_eq_left hf, Option.some.injEq] at hs
      exact hs ▸ expand_invariant h hf
    · simp [advance, hf] at hs
  | deliver f =>
    by_cases hf : f ∈ state.inFlight
    · simp only [advance, ite_eq_left hf, Option.some.injEq] at hs
      exact hs ▸ deliver_invariant h hf
    · simp [advance, hf] at hs

theorem advance_known_subset {next : Fact → Finset Fact} {state after : State Fact}
    {action : Action Fact} (h : advance next state action = some after) : state.known ⊆ after.known := by
  cases action with
  | expand f =>
    by_cases hf : f ∈ state.pending
    · simp only [advance, ite_eq_left hf, Option.some.injEq] at h
      subst after
      exact le_rfl
    · simp [advance, hf] at h
  | deliver f =>
    by_cases hf : f ∈ state.inFlight
    · simp only [advance, ite_eq_left hf, Option.some.injEq] at h
      subst after
      exact Finset.subset_insert _ _
    · simp [advance, hf] at h

def State.work (state : State Fact) : Nat := state.known.card + state.expanded.card

/-- Every permitted event consumes a distinct publication or expansion. -/
theorem advance_work {next : Fact → Finset Fact} {seed : Finset Fact} {state after : State Fact}
    (h : Invariant next seed state) {action : Action Fact} (ha : advance next state action = some after) :
    after.work = state.work + 1 := by
  cases action with
  | expand f =>
    by_cases hf : f ∈ state.pending
    · simp only [advance, ite_eq_left hf, Option.some.injEq] at ha
      subst after
      simp [State.work, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hf).2, Nat.add_assoc]
    · simp [advance, hf] at ha
  | deliver f =>
    by_cases hf : f ∈ state.inFlight
    · have hf' : f ∉ state.known := fun hm => Finset.disjoint_left.mp h.inFlight_unpublished hm hf
      simp only [advance, ite_eq_left hf, Option.some.injEq] at ha
      subst after
      simp [State.work, Finset.card_insert_of_notMem hf']
      omega
    · simp [advance, hf] at ha

theorem available_of_open (state : State Fact) (next : Fact → Finset Fact)
    (h : state.complete = false) : ∃ action after, advance next state action = some after := by
  by_cases he : state.pending = ∅
  · have hf : state.inFlight.Nonempty := by simpa [State.complete, he, Finset.nonempty_iff_ne_empty] using h
    obtain ⟨f, hf⟩ := hf
    exact ⟨.deliver f, ⟨insert f state.known, state.expanded, state.inFlight.erase f⟩,
      by simp [advance, hf]⟩
  · obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr he
    exact ⟨.expand f, ⟨state.known, insert f state.expanded, state.inFlight ∪ (next f \ state.known)⟩,
      by simp [advance, hf]⟩

/-- Every completed interleaving publishes the exact least closed relation. -/
theorem complete_exact {next : Fact → Finset Fact} {seed : Finset Fact} {state : State Fact}
    (hi : Invariant next seed state) (hc : state.complete = true) {fact : Fact} :
    fact ∈ state.known ↔ SemiNaive.Reach next seed fact := by
  have hc' : state.pending = ∅ ∧ state.inFlight = ∅ := by simpa [State.complete] using hc
  refine ⟨fun h => hi.justified fact (Finset.mem_union_left _ h), ?_⟩
  have hx : state.known ⊆ state.expanded := Finset.sdiff_eq_empty_iff_subset.mp hc'.1
  intro h
  induction h with
  | seed h => exact hi.seeded h
  | step _ h ih => simpa [hc'.2] using hi.covered _ (hx ih) h

def run (next : Fact → Finset Fact) (state : State Fact) : List (Action Fact) → Option (State Fact)
  | [] => some state
  | action :: rest => (advance next state action).bind fun after => run next after rest

theorem run_preserves {next : Fact → Finset Fact} {seed : Finset Fact}
    {state after : State Fact} (h : Invariant next seed state) {actions : List (Action Fact)}
    (hr : run next state actions = some after) :
    Invariant next seed after ∧ after.work = state.work + actions.length := by
  induction actions generalizing state with
  | nil =>
    have he : state = after := by simpa [run] using hr
    subst after
    exact ⟨h, rfl⟩
  | cons action actions ih =>
    cases ha : advance next state action with
    | none => simp [run, ha] at hr
    | some middle =>
      simp only [run, ha, Option.bind_some] at hr
      obtain ⟨hi, ht⟩ := ih (advance_invariant h ha) hr
      exact ⟨hi, by rw [ht, advance_work h ha]; simp; omega⟩

theorem Invariant.work_le {next : Fact → Finset Fact} {seed carrier : Finset Fact} {state : State Fact}
    (hi : Invariant next seed state) (hc : Table.Closed (SemiNaive.unary next) seed carrier) :
    state.work ≤ 2 * carrier.card := by
  have reachable (f : Fact) (h : SemiNaive.Reach next seed f) : f ∈ carrier := by
    induction h with
    | seed h => exact hc.1 h
    | step _ h ih => exact hc.2 (Finset.mem_biUnion.mpr ⟨_, ih, h⟩)
  have hk : state.known ⊆ carrier := fun _ h => reachable _ (hi.justified _ (Finset.mem_union_left _ h))
  have hp := Finset.card_le_card (hi.expanded_known.trans hk)
  have hknown := Finset.card_le_card hk
  unfold State.work
  omega

/-- Every valid finite interleaving reaches quiescence by the publication
and expansion bound. Pausing before then preserves outstanding messages. -/
theorem complete_of_run_budget {next : Fact → Finset Fact} {seed carrier : Finset Fact}
    {state after : State Fact} (hi : Invariant next seed state)
    (hc : Table.Closed (SemiNaive.unary next) seed carrier) {actions : List (Action Fact)}
    (hr : run next state actions = some after) (hbudget : 2 * carrier.card ≤ state.work + actions.length) :
    after.complete = true := by
  obtain ⟨ha, ht⟩ := run_preserves hi hr
  cases hd : after.complete with
  | true => rfl
  | false =>
    obtain ⟨action, following, hs⟩ := available_of_open after next hd
    have hi' := advance_invariant ha hs
    have hbound := hi'.work_le hc
    have hgrow := advance_work ha hs
    omega

/-- A worker's pending expansion records are separate from messages
awaiting delivery to the global publication state. -/
def State.workerPending {Worker : Type} [DecidableEq Worker] (state : State Fact)
    (owner : Fact → Worker) (worker : Worker) : Finset Fact :=
  state.pending.filter (fun f => owner f = worker)

/-- The global completion event cannot precede a delayed publication. -/
theorem open_of_inFlight {state : State Fact} (h : state.inFlight.Nonempty) : state.complete = false := by
  have he : state.inFlight ≠ ∅ := Finset.nonempty_iff_ne_empty.mp h
  simp [State.complete, he]

private def exampleNext (n : Nat) : Finset Nat := if n = 0 then {1} else ∅

private def delayed : State Nat :=
  (advance exampleNext (initial {0}) (.expand 0)).getD (initial ∅)

#guard delayed.workerPending (fun f => f % 2) 0 == ∅
#guard delayed.workerPending (fun f => f % 2) 1 == ∅
#guard delayed.complete == false
#guard ((run exampleNext delayed [.deliver 1, .expand 1]).map State.complete) == some true

end RwLog.Optimized.ParallelClosure
