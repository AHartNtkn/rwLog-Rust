import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union

/-!
# Incremental tables over a certified finite carrier

A table separates processed facts from a pending generation. A transfer
computes the new consequences for that generation. Saturation spends at most
one round per fact in the finite carrier and computes the least set closed
under the transfer and containing the seed facts.
-/


namespace RwLog.Optimized

/-- The exact new consequences of a transfer when a generation is added.
`delta` may rediscover a consequence. The table filters those duplicates. -/
structure SemiNaive (Fact : Type) [DecidableEq Fact] where
  full : Finset Fact → Finset Fact
  delta : Finset Fact → Finset Fact → Finset Fact
  mono : ∀ {a b}, a ⊆ b → full a ⊆ full b
  exact_delta : ∀ old fresh, full (old ∪ fresh) = full old ∪ delta old fresh

/-- Facts in the pending generation are available to readers and still need
to be processed by the transfer. -/
structure Table (Fact : Type) where
  processed : Finset Fact
  pending : Finset Fact

namespace Table

variable {Fact : Type} [DecidableEq Fact]

/-- All exact facts available to consumers of this table. -/
def known (t : Table Fact) : Finset Fact := t.processed ∪ t.pending

/-- Insert facts without sending known facts back through the transfer. -/
def insert (t : Table Fact) (facts : Finset Fact) : Table Fact :=
  ⟨t.processed, t.pending ∪ (facts \ t.known)⟩

theorem known_insert (t : Table Fact) (facts : Finset Fact) :
    (t.insert facts).known = t.known ∪ facts := by
  ext f
  simp only [known, insert, Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- The new part of an insertion is disjoint from all previously known facts. -/
theorem new_insert (t : Table Fact) (facts : Finset Fact) :
    (t.insert facts).known \ t.known = facts \ t.known := by
  rw [known_insert]
  ext f
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- A reader first receives the retained exact answers under its restriction. -/
def snapshot (t : Table Fact) (accept : Fact → Bool) : Finset Fact :=
  t.known.filter (fun f => accept f = true)

/-- A reader that has consumed the old snapshot sees just its new matching
facts. A fact identity is independent of its producer. -/
def updates (old current : Table Fact) (accept : Fact → Bool) : Finset Fact :=
  (current.known \ old.known).filter (fun f => accept f = true)

theorem snapshot_updates {old current : Table Fact} (h : old.known ⊆ current.known)
    (accept : Fact → Bool) :
    old.snapshot accept ∪ old.updates current accept = current.snapshot accept := by
  ext f
  simp only [snapshot, updates, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  have hi : f ∈ old.known → f ∈ current.known := fun hf => h hf
  tauto

theorem updates_disjoint (old current : Table Fact) (accept : Fact → Bool) :
    Disjoint (old.snapshot accept) (old.updates current accept) := by
  refine Finset.disjoint_left.mpr ?_
  intro f hf hg
  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hg).1).2 (Finset.mem_filter.mp hf).1

/-- Nullary consequences belong to the first generation with the seeds. -/
def initial (transfer : SemiNaive Fact) (seed : Finset Fact) : Table Fact :=
  ⟨∅, seed ∪ transfer.full ∅⟩

/-- Process one generation. The table keeps its old facts and creates a new
generation containing only newly enabled facts. -/
def advance (transfer : SemiNaive Fact) (t : Table Fact) : Table Fact :=
  ⟨t.known, transfer.delta t.processed t.pending \ t.known⟩

theorem advance_disjoint (transfer : SemiNaive Fact) (t : Table Fact) :
    Disjoint (t.advance transfer).processed (t.advance transfer).pending :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₂).2 h₁

theorem known_advance (transfer : SemiNaive Fact) (t : Table Fact) :
    (t.advance transfer).known = t.known ∪ transfer.delta t.processed t.pending := by
  ext f
  simp only [advance, known, Finset.mem_union, Finset.mem_sdiff]
  tauto

theorem advance_pending (transfer : SemiNaive Fact) (t : Table Fact) :
    (t.advance transfer).pending = (t.advance transfer).known \ t.known := by
  rw [known_advance]
  ext f
  simp only [advance, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- A closed candidate contains the seeds and every consequence of its facts. -/
def Closed (transfer : SemiNaive Fact) (seed facts : Finset Fact) : Prop :=
  seed ⊆ facts ∧ transfer.full facts ⊆ facts

/-- Processed consequences have already been recorded. All recorded facts
belong to every closed candidate. -/
structure Invariant (transfer : SemiNaive Fact) (seed : Finset Fact) (t : Table Fact) :
    Prop where
  disjoint : Disjoint t.processed t.pending
  seeded : seed ⊆ t.known
  processedClosed : transfer.full t.processed ⊆ t.known
  least : ∀ {candidate}, Closed transfer seed candidate → t.known ⊆ candidate

theorem initial_invariant (transfer : SemiNaive Fact) (seed : Finset Fact) :
    Invariant transfer seed (initial transfer seed) := by
  have eq : (initial transfer seed).known = seed ∪ transfer.full ∅ := by
    simp [initial, known]
  refine ⟨by simp [initial], ?_, ?_, ?_⟩
  · rw [eq]; exact Finset.subset_union_left
  · rw [eq]; exact Finset.subset_union_right
  · intro candidate h
    rw [eq]
    exact Finset.union_subset h.1 (fun _ hf => h.2 (transfer.mono (Finset.empty_subset _) hf))

theorem Invariant.advance {transfer : SemiNaive Fact} {seed : Finset Fact} {t : Table Fact}
    (h : Invariant transfer seed t) : Invariant transfer seed (t.advance transfer) := by
  have hdelta : transfer.delta t.processed t.pending ⊆ transfer.full t.known := by
    rw [known, transfer.exact_delta]
    exact Finset.subset_union_right
  refine ⟨advance_disjoint transfer t, ?_, ?_, ?_⟩
  · rw [known_advance]
    exact h.seeded.trans Finset.subset_union_left
  · rw [known_advance]
    change transfer.full (t.processed ∪ t.pending) ⊆ _
    rw [transfer.exact_delta]
    exact Finset.union_subset (h.processedClosed.trans Finset.subset_union_left)
      Finset.subset_union_right
  · intro candidate hc
    rw [known_advance]
    exact Finset.union_subset (h.least hc) (hdelta.trans ((transfer.mono (h.least hc)).trans hc.2))

/-- A budget returns a table with its current pending generation intact. -/
def run (transfer : SemiNaive Fact) : ℕ → Table Fact → Table Fact
  | 0, t => t
  | n + 1, t => if t.pending = ∅ then t else run transfer n (t.advance transfer)

theorem Invariant.run {transfer : SemiNaive Fact} {seed : Finset Fact} {t : Table Fact}
    (h : Invariant transfer seed t) (n : ℕ) : Invariant transfer seed (t.run transfer n) := by
  induction n generalizing t with
  | zero => exact h
  | succ n ih =>
    rw [Table.run]
    split
    · exact h
    · exact ih h.advance

/-- An empty pending generation is a checked completion condition when the
table invariant holds. -/
theorem Invariant.closed_of_done {transfer : SemiNaive Fact} {seed : Finset Fact} {t : Table Fact}
    (h : Invariant transfer seed t) (done : t.pending = ∅) :
    Closed transfer seed t.known := by
  refine ⟨h.seeded, ?_⟩
  have ht : t.known = t.processed := by simp [known, done]
  simpa only [ht] using h.processedClosed

private theorem card_processed_lt_known {t : Table Fact} (hd : Disjoint t.processed t.pending)
    (hne : t.pending ≠ ∅) : t.processed.card < t.known.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left, ?_⟩
  intro he
  obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hk : f ∈ t.known := Finset.mem_union_right _ hf
  have hp : f ∈ t.processed := he ▸ hk
  exact (Finset.disjoint_left.mp hd hp) hf

theorem run_done_of_budget {transfer : SemiNaive Fact} {seed carrier : Finset Fact} {t : Table Fact}
    (h : Invariant transfer seed t) (hc : Closed transfer seed carrier) (n : ℕ)
    (budget : carrier.card ≤ t.processed.card + n) : (t.run transfer n).pending = ∅ := by
  induction n generalizing t with
  | zero =>
    change t.pending = ∅
    by_contra hne
    have hp := card_processed_lt_known h.disjoint hne
    have hk := Finset.card_le_card (h.least hc)
    omega
  | succ n ih =>
    rw [Table.run]
    split
    · assumption
    · rename_i hne
      apply ih h.advance
      have hp := card_processed_lt_known h.disjoint hne
      change carrier.card ≤ t.known.card + n
      omega

/-- Saturation on a certified finite carrier. The caller's proof that the
carrier is closed supplies the termination contract. -/
def saturate (transfer : SemiNaive Fact) (seed carrier : Finset Fact) : Table Fact :=
  (initial transfer seed).run transfer carrier.card

theorem saturate_done {transfer : SemiNaive Fact} {seed carrier : Finset Fact}
    (hc : Closed transfer seed carrier) : (saturate transfer seed carrier).pending = ∅ :=
  run_done_of_budget (initial_invariant transfer seed) hc carrier.card (by simp [initial])

theorem saturate_least {transfer : SemiNaive Fact} {seed carrier : Finset Fact}
    (hc : Closed transfer seed carrier) :
    let result := (saturate transfer seed carrier).known
    Closed transfer seed result ∧ ∀ {candidate}, Closed transfer seed candidate → result ⊆ candidate := by
  have h := (initial_invariant transfer seed).run carrier.card
  exact ⟨h.closed_of_done (saturate_done hc), h.least⟩


/-- A completed table solves the fixed-point equation, with no extra facts
besides seeds and consequences. -/
theorem saturate_fixed {transfer : SemiNaive Fact} {seed carrier : Finset Fact}
    (hc : Closed transfer seed carrier) :
    let result := (saturate transfer seed carrier).known
    seed ∪ transfer.full result = result := by
  dsimp only
  obtain ⟨hclosed, hleast⟩ := saturate_least hc
  have hsubset := Finset.union_subset hclosed.1 hclosed.2
  refine Finset.Subset.antisymm hsubset (hleast ⟨Finset.subset_union_left, ?_⟩)
  exact (transfer.mono hsubset).trans Finset.subset_union_right

/-- Link finite saturation to an inductively defined logical meaning. The
caller supplies soundness of the transfer and induction into closed tables. -/
theorem mem_saturate_iff {transfer : SemiNaive Fact} {seed carrier : Finset Fact}
    (hc : Closed transfer seed carrier) (meaning : Fact → Prop)
    (seed_sound : ∀ f ∈ seed, meaning f)
    (transfer_sound : ∀ facts : Finset Fact, (∀ f ∈ facts, meaning f) →
      ∀ f ∈ transfer.full facts, meaning f)
    (into_closed : ∀ {candidate}, Closed transfer seed candidate →
      ∀ {f}, meaning f → f ∈ candidate) (f : Fact) :
    f ∈ (saturate transfer seed carrier).known ↔ meaning f := by
  classical
  obtain ⟨hclosed, hleast⟩ := saturate_least hc
  constructor
  · intro hf
    let relevant := carrier.filter meaning
    have relevance : Closed transfer seed relevant := by
      refine ⟨?_, ?_⟩
      · intro g hg
        exact Finset.mem_filter.mpr ⟨hc.1 hg, seed_sound g hg⟩
      · intro g hg
        have inside : relevant ⊆ carrier := fun _ h => (Finset.mem_filter.mp h).1
        exact Finset.mem_filter.mpr ⟨hc.2 (transfer.mono inside hg),
          transfer_sound relevant (fun _ h => (Finset.mem_filter.mp h).2) g hg⟩
    exact (Finset.mem_filter.mp (hleast relevance hf)).2
  · exact into_closed hclosed

/-- An unseeded positive cycle cannot create any facts. -/
theorem saturate_unseeded {transfer : SemiNaive Fact} {carrier : Finset Fact}
    (hc : Closed transfer ∅ carrier) (noNullary : transfer.full ∅ = ∅) :
    (saturate transfer ∅ carrier).known = ∅ := by
  obtain ⟨_, hleast⟩ := saturate_least hc
  have emptyClosed : Closed transfer ∅ ∅ := by simp [Closed, noNullary]
  exact Finset.subset_empty.mp (hleast emptyClosed)

end Table

namespace SemiNaive

variable {Fact : Type} [DecidableEq Fact]

/-- Unary inferences use an indexed lookup from each pending fact to its
consequences. No old adjacency row is revisited by this transfer. -/
def unary (next : Fact → Finset Fact) : SemiNaive Fact where
  full facts := facts.biUnion next
  delta _ fresh := fresh.biUnion next
  mono := Finset.biUnion_subset_biUnion_of_subset_left next
  exact_delta _ _ := Finset.union_biUnion

/-- A seed or a finite path from a seed through the indexed adjacency
relation. Multiple paths to a fact have the same observation. -/
inductive Reach (next : Fact → Finset Fact) (seed : Finset Fact) : Fact → Prop where
  | seed {f : Fact} : f ∈ seed → Reach next seed f
  | step {f g : Fact} : Reach next seed f → g ∈ next f → Reach next seed g

theorem unary_saturate_iff_reach {next : Fact → Finset Fact} {seed carrier : Finset Fact}
    (hc : Table.Closed (unary next) seed carrier) (f : Fact) :
    f ∈ (Table.saturate (unary next) seed carrier).known ↔ Reach next seed f := by
  refine Table.mem_saturate_iff hc (Reach next seed) (fun _ hs => .seed hs) ?_ ?_ f
  · intro facts hs g hg
    obtain ⟨v, hv, hstep⟩ := Finset.mem_biUnion.mp hg
    exact .step (hs v hv) hstep
  · intro candidate hclosed g hreach
    induction hreach with
    | seed hs => exact hclosed.1 hs
    | step _ he ih => exact hclosed.2 (Finset.mem_biUnion.mpr ⟨_, ih, he⟩)

/-- Binary inferences over distinct argument positions. The same fact may be
used in both positions. No assumption of symmetric transfer is required. -/
def join (consequences : Fact → Fact → Finset Fact) (left right : Finset Fact) : Finset Fact :=
  left.biUnion fun a => right.biUnion (consequences a)

/-- The three cases where at least one of the premises is new. -/
def joinDelta (consequences : Fact → Fact → Finset Fact)
    (leftOld leftNew rightOld rightNew : Finset Fact) : Finset Fact :=
  join consequences leftNew rightOld ∪
    join consequences leftOld rightNew ∪
    join consequences leftNew rightNew

theorem join_mono {consequences : Fact → Fact → Finset Fact} {a b c d : Finset Fact}
    (ha : a ⊆ b) (hc : c ⊆ d) : join consequences a c ⊆ join consequences b d := by
  unfold join
  exact (Finset.biUnion_subset_biUnion_of_subset_left _ ha).trans
    (Finset.biUnion_mono fun f _ => Finset.biUnion_subset_biUnion_of_subset_left _ hc)

theorem joinDelta_exact (consequences : Fact → Fact → Finset Fact)
    (leftOld leftNew rightOld rightNew : Finset Fact) :
    join consequences (leftOld ∪ leftNew) (rightOld ∪ rightNew) =
      join consequences leftOld rightOld ∪ joinDelta consequences leftOld leftNew rightOld rightNew := by
  unfold joinDelta join
  simp only [Finset.union_biUnion, Finset.biUnion_union]
  ac_rfl

/-- A positive binary transfer with nonlinear uses of the same table. -/
def binary (consequences : Fact → Fact → Finset Fact) : SemiNaive Fact where
  full facts := join consequences facts facts
  delta old fresh := joinDelta consequences old fresh old fresh
  mono h := join_mono h h
  exact_delta old fresh := joinDelta_exact consequences old fresh old fresh

end SemiNaive

section Counting
variable {Left Right : Type} [DecidableEq Left] [DecidableEq Right]

/-- Cartesian candidates whose left or right fact is new. Filtering by a
constraint can lose candidates but cannot increase this product bound. -/
def changedPairs (leftOld leftNew : Finset Left) (rightOld rightNew : Finset Right) :
    Finset (Left × Right) :=
  leftNew ×ˢ rightOld ∪ leftOld ×ˢ rightNew ∪ leftNew ×ˢ rightNew

theorem changedPairs_exact (leftOld leftNew : Finset Left) (rightOld rightNew : Finset Right)
    (hl : Disjoint leftOld leftNew) (hr : Disjoint rightOld rightNew) :
    changedPairs leftOld leftNew rightOld rightNew =
      ((leftOld ∪ leftNew) ×ˢ (rightOld ∪ rightNew)) \ (leftOld ×ˢ rightOld) := by
  ext ⟨l, r⟩
  have noLeft : l ∈ leftOld → l ∈ leftNew → False :=
    fun ha hb => Finset.disjoint_left.mp hl ha hb
  have noRight : r ∈ rightOld → r ∈ rightNew → False :=
    fun ha hb => Finset.disjoint_left.mp hr ha hb
  simp only [changedPairs, Finset.mem_union, Finset.mem_sdiff, Finset.mem_product]
  tauto

/-- For separate old and new generations, the three candidate blocks are
disjoint, so the product accounting includes each candidate exactly once. -/
theorem changedPairs_card {leftOld leftNew : Finset Left} {rightOld rightNew : Finset Right}
    (hl : Disjoint leftOld leftNew) (hr : Disjoint rightOld rightNew) :
    (changedPairs leftOld leftNew rightOld rightNew).card =
      leftNew.card * rightOld.card + leftOld.card * rightNew.card + leftNew.card * rightNew.card := by
  have disjointLeft {A B : Finset Right} :
      Disjoint (leftOld ×ˢ A) (leftNew ×ˢ B) := by
    refine Finset.disjoint_left.mpr ?_
    intro _ ha hb
    exact (Finset.disjoint_left.mp hl (Finset.mem_product.mp ha).1) (Finset.mem_product.mp hb).1
  have disjointRight {A B : Finset Left} :
      Disjoint (A ×ˢ rightOld) (B ×ˢ rightNew) := by
    refine Finset.disjoint_left.mpr ?_
    intro _ ha hb
    exact (Finset.disjoint_left.mp hr (Finset.mem_product.mp ha).2) (Finset.mem_product.mp hb).2
  unfold changedPairs
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disjointRight, disjointLeft⟩),
    Finset.card_union_of_disjoint disjointLeft.symm]
  simp only [Finset.card_product]

end Counting
end RwLog.Optimized
