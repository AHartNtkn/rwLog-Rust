import RwLog.Optimized.Table

/-!
# Maintaining finite unary closure across revisions

Changed seeds and the targets of changed edges start the affected region.
Old and current outgoing edges close that region, so facts outside it keep
their old meaning. Affected facts are rederived from current seeds and from
current edges entering the region from retained facts.
-/

namespace RwLog.Optimized.RevisionClosure

variable {Fact : Type} [DecidableEq Fact]

structure Snapshot (Fact : Type) where
  seeds : Finset Fact
  edges : Finset (Fact × Fact)

structure Edit (Fact : Type) where
  addSeeds : Finset Fact
  removeSeeds : Finset Fact
  addEdges : Finset (Fact × Fact)
  removeEdges : Finset (Fact × Fact)

/-- A simultaneous removal and addition leaves the fact present. -/
def Snapshot.apply (old : Snapshot Fact) (edit : Edit Fact) : Snapshot Fact :=
  ⟨(old.seeds \ edit.removeSeeds) ∪ edit.addSeeds, (old.edges \ edit.removeEdges) ∪ edit.addEdges⟩

private def changedBy {α : Type} [DecidableEq α] (old added removed : Finset α) : Finset α :=
  (added \ old) ∪ ((removed ∩ old) \ added)

private theorem changedBy_eq {α : Type} [DecidableEq α] (old added removed : Finset α) :
    changedBy old added removed =
      (old \ ((old \ removed) ∪ added)) ∪ (((old \ removed) ∪ added) \ old) := by
  ext x
  simp only [changedBy, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
  tauto

/-- Use actual additions and deletions, so an edit that does no work on the
input sets does not start a region. -/
def changedRoots (old : Snapshot Fact) (edit : Edit Fact) : Finset Fact :=
  changedBy old.seeds edit.addSeeds edit.removeSeeds ∪
    (changedBy old.edges edit.addEdges edit.removeEdges).image Prod.snd

theorem changedRoots_eq (old : Snapshot Fact) (edit : Edit Fact) :
    changedRoots old edit =
      ((old.seeds \ (old.apply edit).seeds) ∪ ((old.apply edit).seeds \ old.seeds)) ∪
      (((old.edges \ (old.apply edit).edges) ∪ ((old.apply edit).edges \ old.edges)).image Prod.snd) := by
  simp only [changedRoots, changedBy_eq, Snapshot.apply]

/-- Both indexes answer exact lookups over the same immutable edge set. -/
structure Index (edges : Finset (Fact × Fact)) where
  outgoing : Fact → Finset Fact
  incoming : Fact → Finset Fact
  outgoing_exact : ∀ a b, b ∈ outgoing a ↔ (a, b) ∈ edges
  incoming_exact : ∀ a b, a ∈ incoming b ↔ (a, b) ∈ edges

/-- An executable index for an explicit edge set. The maintenance routine
can also receive cached forward and reverse indexes satisfying `Index`. -/
def Index.ofEdges (edges : Finset (Fact × Fact)) : Index edges where
  outgoing a := (edges.filter fun e => e.1 = a).image Prod.snd
  incoming b := (edges.filter fun e => e.2 = b).image Prod.fst
  outgoing_exact a b := by
    constructor
    · intro h
      obtain ⟨⟨x, y⟩, hm, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨he, rfl⟩ := Finset.mem_filter.1 hm
      exact he
    · intro h
      exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩
  incoming_exact a b := by
    constructor
    · intro h
      obtain ⟨⟨x, y⟩, hm, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨he, rfl⟩ := Finset.mem_filter.1 hm
      exact he
    · intro h
      exact Finset.mem_image.2 ⟨(a, b), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩

structure Fits (carrier : Finset Fact) (source : Snapshot Fact) : Prop where
  seeds : source.seeds ⊆ carrier
  edges : ∀ e ∈ source.edges, e.1 ∈ carrier ∧ e.2 ∈ carrier

theorem Fits.apply {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (h : Fits carrier old) (hs : edit.addSeeds ⊆ carrier)
    (he : ∀ e ∈ edit.addEdges, e.1 ∈ carrier ∧ e.2 ∈ carrier) : Fits carrier (old.apply edit) := by
  constructor
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact h.seeds (Finset.mem_sdiff.1 hx).1
    · exact hs hx
  · intro e he'
    rcases Finset.mem_union.1 he' with hm | hm
    · exact h.edges e (Finset.mem_sdiff.1 hm).1
    · exact he e hm

omit [DecidableEq Fact] in
private theorem outgoing_inside {carrier : Finset Fact} {r : Snapshot Fact}
    (h : Fits carrier r) (index : Index r.edges) (x : Fact) : index.outgoing x ⊆ carrier :=
  fun y hy => (h.edges (x, y) ((index.outgoing_exact _ _).1 hy)).2

private theorem roots_inside {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (hOld : Fits carrier old) (hNew : Fits carrier (old.apply edit)) : changedRoots old edit ⊆ carrier := by
  intro x hx
  rw [changedRoots_eq] at hx
  rcases Finset.mem_union.1 hx with hx | hx
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact hOld.seeds (Finset.mem_sdiff.1 hx).1
    · exact hNew.seeds (Finset.mem_sdiff.1 hx).1
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 he with he | he
    · exact (hOld.edges e (Finset.mem_sdiff.1 he).1).2
    · exact (hNew.edges e (Finset.mem_sdiff.1 he).1).2

private def transfer (next : Fact → Finset Fact) := SemiNaive.unary next

private theorem closed_of_rows {next : Fact → Finset Fact} {seed carrier : Finset Fact}
    (hs : seed ⊆ carrier) (hn : ∀ x ∈ carrier, next x ⊆ carrier) :
    Table.Closed (transfer next) seed carrier := by
  refine ⟨hs, ?_⟩
  intro f hf
  obtain ⟨x, hx, hf⟩ := Finset.mem_biUnion.1 hf
  exact hn x hx hf

private theorem snapshot_closed {carrier : Finset Fact} {r : Snapshot Fact}
    (h : Fits carrier r) (index : Index r.edges) : Table.Closed (transfer index.outgoing) r.seeds carrier :=
  closed_of_rows h.seeds (fun x _ => outgoing_inside h index x)

/-- Run the same generations as `Table.run` and count an expansion for each
pending row. For unary transfer, one expansion invokes one successor lookup. -/
private def runCount (next : Fact → Finset Fact) : Nat → Table Fact → Table Fact × Nat
  | 0, table => (table, 0)
  | n + 1, table =>
    if table.pending = ∅ then (table, 0)
    else
      let after := runCount next n (table.advance (transfer next))
      (after.1, table.pending.card + after.2)

private theorem runCount_table (next : Fact → Finset Fact) (budget : Nat) (table : Table Fact) :
    (runCount next budget table).1 = table.run (transfer next) budget := by
  induction budget generalizing table with
  | zero => rfl
  | succ n ih =>
    by_cases hd : table.pending = ∅ <;> simp [runCount, Table.run, hd, ih]

private theorem runCount_expansions (next : Fact → Finset Fact) (budget : Nat) (table : Table Fact)
    (h : Disjoint table.processed table.pending) :
    table.processed.card + (runCount next budget table).2 = (runCount next budget table).1.processed.card := by
  induction budget generalizing table with
  | zero => simp [runCount]
  | succ n ih =>
    by_cases hd : table.pending = ∅
    · simp [runCount, hd]
    · simp only [runCount, hd, ↓reduceIte]
      have ha := ih (table.advance (transfer next)) (Table.advance_disjoint _ _)
      have he : (table.advance (transfer next)).processed.card = table.processed.card + table.pending.card :=
        Finset.card_union_of_disjoint h
      rw [he] at ha
      exact (Nat.add_assoc _ _ _).symm.trans ha

def saturateCounted (next : Fact → Finset Fact) (seed carrier : Finset Fact) : Finset Fact × Nat :=
  let out := runCount next carrier.card (Table.initial (transfer next) seed)
  (out.1.known, out.2)

theorem saturateCounted_facts (next : Fact → Finset Fact) (seed carrier : Finset Fact) :
    (saturateCounted next seed carrier).1 = (Table.saturate (transfer next) seed carrier).known := by
  unfold saturateCounted Table.saturate
  dsimp only
  rw [runCount_table]

theorem saturateCounted_work {next : Fact → Finset Fact} {seed carrier : Finset Fact}
    (h : Table.Closed (transfer next) seed carrier) :
    (saturateCounted next seed carrier).2 = (saturateCounted next seed carrier).1.card := by
  have hw := runCount_expansions next carrier.card (Table.initial (transfer next) seed) (by simp [Table.initial])
  rw [runCount_table] at hw
  have he : (Table.saturate (transfer next) seed carrier).known =
      (Table.saturate (transfer next) seed carrier).processed := by simp [Table.known, Table.saturate_done h]
  rw [saturateCounted_facts, he]
  simpa only [saturateCounted, Table.saturate, Table.initial, Finset.card_empty, Nat.zero_add] using hw

private def bothNext {old current : Finset (Fact × Fact)}
    (oldIndex : Index old) (currentIndex : Index current) (f : Fact) : Finset Fact :=
  oldIndex.outgoing f ∪ currentIndex.outgoing f

private theorem identification_closed {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (hOld : Fits carrier old) (hNew : Fits carrier (old.apply edit))
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges) :
    Table.Closed (transfer (bothNext oldIndex currentIndex)) (changedRoots old edit) carrier :=
  closed_of_rows (roots_inside hOld hNew) (fun x _ =>
    Finset.union_subset (outgoing_inside hOld oldIndex x) (outgoing_inside hNew currentIndex x))

def identify (carrier : Finset Fact) (old : Snapshot Fact) (edit : Edit Fact)
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges) : Finset Fact × Nat :=
  saturateCounted (bothNext oldIndex currentIndex) (changedRoots old edit) carrier

def boundary {edges : Finset (Fact × Fact)} (index : Index edges) (retained region : Finset Fact) : Finset Fact :=
  region.filter fun f => (index.incoming f ∩ retained).Nonempty

def repairSeeds {current : Snapshot Fact} (index : Index current.edges) (retained region : Finset Fact) : Finset Fact :=
  (current.seeds ∩ region) ∪ boundary index retained region

def repairNext {edges : Finset (Fact × Fact)} (index : Index edges) (region : Finset Fact) (f : Fact) : Finset Fact :=
  index.outgoing f ∩ region

private theorem repair_closed {current : Snapshot Fact} (index : Index current.edges) (retained region : Finset Fact) :
    Table.Closed (transfer (repairNext index region)) (repairSeeds index retained region) region := by
  refine closed_of_rows (Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)) ?_
  exact fun _ _ => Finset.inter_subset_right

structure Work where
  identifyOldRows : Nat
  identifyCurrentRows : Nat
  repairIncomingRows : Nat
  repairOutgoingRows : Nat
  deriving DecidableEq, Repr

structure Report (Fact : Type) where
  affected : Finset Fact
  retained : Finset Fact
  rebuilt : Finset Fact
  work : Work

def Report.known (report : Report Fact) : Finset Fact := report.retained ∪ report.rebuilt

/-- Repair only the affected region. Work counts lookup requests separately
for identification, the current boundary, and the current repair expansion.
Index construction, set operations, and the cost of a lookup are separate. -/
def maintain (carrier : Finset Fact) (old : Snapshot Fact) (edit : Edit Fact)
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges)
    (oldKnown : Finset Fact) : Report Fact :=
  let impact := identify carrier old edit oldIndex currentIndex
  let region := impact.1
  let retained := oldKnown \ region
  let rebuilt := saturateCounted (repairNext currentIndex region) (repairSeeds currentIndex retained region) region
  ⟨region, retained, rebuilt.1, ⟨impact.2, impact.2, region.card, rebuilt.2⟩⟩

theorem identify_exact {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (hOld : Fits carrier old) (hCurrent : Fits carrier (old.apply edit))
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges) (f : Fact) :
    f ∈ (identify carrier old edit oldIndex currentIndex).1 ↔
      SemiNaive.Reach (bothNext oldIndex currentIndex) (changedRoots old edit) f := by
  rw [identify, saturateCounted_facts]
  exact SemiNaive.unary_saturate_iff_reach (identification_closed hOld hCurrent _ _) f

private theorem reach_transfer_outside {old current : Snapshot Fact}
    (oldIndex : Index old.edges) (currentIndex : Index current.edges) (region : Finset Fact)
    (hforward : ∀ x ∈ region, oldIndex.outgoing x ⊆ region)
    (hseed : ∀ x ∈ old.seeds, x ∉ current.seeds → x ∈ region)
    (hedge : ∀ x y, y ∈ oldIndex.outgoing x → y ∉ currentIndex.outgoing x → y ∈ region)
    {f : Fact} (hold : SemiNaive.Reach oldIndex.outgoing old.seeds f) (hOut : f ∉ region) :
    SemiNaive.Reach currentIndex.outgoing current.seeds f := by
  induction hold with
  | seed hs =>
    apply SemiNaive.Reach.seed
    by_contra hn
    exact hOut (hseed _ hs hn)
  | @step x y _ he ih =>
    have hx : x ∉ region := fun hx => hOut (hforward x hx he)
    apply SemiNaive.Reach.step (ih hx)
    by_contra hn
    exact hOut (hedge x y he hn)

/-- Outside the identified region neither revision can use a changed seed
or a changed edge on any derivation of the observed fact. -/
theorem outside_region {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (hOld : Fits carrier old) (hCurrent : Fits carrier (old.apply edit))
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges) {f : Fact}
    (hf : f ∉ (identify carrier old edit oldIndex currentIndex).1) :
    SemiNaive.Reach oldIndex.outgoing old.seeds f ↔
      SemiNaive.Reach currentIndex.outgoing (old.apply edit).seeds f := by
  let region := (identify carrier old edit oldIndex currentIndex).1
  have hroots : changedRoots old edit ⊆ region := fun x hx =>
    (identify_exact hOld hCurrent oldIndex currentIndex x).2 (.seed hx)
  have heu (x y : Fact) (hx : x ∈ region) (hy : y ∈ bothNext oldIndex currentIndex x) : y ∈ region :=
    (identify_exact hOld hCurrent oldIndex currentIndex y).2
      (.step ((identify_exact hOld hCurrent oldIndex currentIndex x).1 hx) hy)
  have hsLeft (x : Fact) (h : x ∈ old.seeds) (hn : x ∉ (old.apply edit).seeds) : x ∈ region := by
    apply hroots
    rw [changedRoots_eq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hn⟩))
  have hsRight (x : Fact) (h : x ∈ (old.apply edit).seeds) (hn : x ∉ old.seeds) : x ∈ region := by
    apply hroots
    rw [changedRoots_eq]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, hn⟩))
  have heLeft (x y : Fact) (h : y ∈ oldIndex.outgoing x) (hn : y ∉ currentIndex.outgoing x) : y ∈ region := by
    apply hroots
    rw [changedRoots_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_union_left _
      (Finset.mem_sdiff.2 ⟨(oldIndex.outgoing_exact _ _).1 h, fun hm => hn ((currentIndex.outgoing_exact _ _).2 hm)⟩), rfl⟩)
  have heRight (x y : Fact) (h : y ∈ currentIndex.outgoing x) (hn : y ∉ oldIndex.outgoing x) : y ∈ region := by
    apply hroots
    rw [changedRoots_eq]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), Finset.mem_union_right _
      (Finset.mem_sdiff.2 ⟨(currentIndex.outgoing_exact _ _).1 h, fun hm => hn ((oldIndex.outgoing_exact _ _).2 hm)⟩), rfl⟩)
  constructor
  · intro hr
    exact reach_transfer_outside oldIndex currentIndex region
      (fun x hx y hy => heu x y hx (Finset.mem_union_left _ hy)) hsLeft heLeft hr hf
  · intro hr
    exact reach_transfer_outside currentIndex oldIndex region
      (fun x hx y hy => heu x y hx (Finset.mem_union_right _ hy)) hsRight heRight hr hf

theorem mem_boundary {edges : Finset (Fact × Fact)} (index : Index edges) {retained region : Finset Fact}
    {d : Fact} : d ∈ boundary index retained region ↔
      d ∈ region ∧ ∃ p ∈ retained, d ∈ index.outgoing p := by
  rw [boundary, Finset.mem_filter]
  constructor
  · rintro ⟨hd, p, hp⟩
    obtain ⟨ha, hr⟩ := Finset.mem_inter.1 hp
    exact ⟨hd, p, hr, (index.outgoing_exact p d).2 ((index.incoming_exact p d).1 ha)⟩
  · rintro ⟨hd, p, hr, ha⟩
    exact ⟨hd, p, Finset.mem_inter.2 ⟨(index.incoming_exact p d).2 ((index.outgoing_exact p d).1 ha), hr⟩⟩

private theorem repair_exact {current : Snapshot Fact} (index : Index current.edges)
    (retained region : Finset Fact)
    (hRetained : ∀ f, f ∈ retained ↔ f ∉ region ∧ SemiNaive.Reach index.outgoing current.seeds f)
    (f : Fact) :
    f ∈ retained ∪ (saturateCounted (repairNext index region) (repairSeeds index retained region) region).1 ↔
      SemiNaive.Reach index.outgoing current.seeds f := by
  have hr (x : Fact) : x ∈ (saturateCounted (repairNext index region) (repairSeeds index retained region) region).1 ↔
      SemiNaive.Reach (repairNext index region) (repairSeeds index retained region) x := by
    rw [saturateCounted_facts]
    exact SemiNaive.unary_saturate_iff_reach (repair_closed index retained region) x
  simp only [Finset.mem_union, hr]
  constructor
  · rintro (hf | hf)
    · exact ((hRetained f).1 hf).2
    · induction hf with
      | seed hs =>
        rcases Finset.mem_union.1 hs with hs | hs
        · exact .seed (Finset.mem_inter.1 hs).1
        · obtain ⟨_, p, hp, he⟩ := (mem_boundary index).1 hs
          exact .step ((hRetained p).1 hp).2 he
      | step _ he ih => exact .step ih (Finset.mem_inter.1 he).1
  · intro hf
    induction hf with
    | @seed f hs =>
      by_cases hInside : f ∈ region
      · exact Or.inr (.seed (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hs, hInside⟩)))
      · exact Or.inl ((hRetained _).2 ⟨hInside, .seed hs⟩)
    | @step p f reach edge ih =>
      by_cases hInside : f ∈ region
      · apply Or.inr
        rcases ih with hkeep | hstep
        · exact .seed (Finset.mem_union_right _ ((mem_boundary index).2 ⟨hInside, p, hkeep, edge⟩))
        · exact .step hstep (Finset.mem_inter.2 ⟨edge, hInside⟩)
      · exact Or.inl ((hRetained _).2 ⟨hInside, .step reach edge⟩)

theorem maintain_reach {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges)
    (hOld : Fits carrier old) (hCurrent : Fits carrier (old.apply edit)) {oldKnown : Finset Fact}
    (hKnown : ∀ f, f ∈ oldKnown ↔ SemiNaive.Reach oldIndex.outgoing old.seeds f) (f : Fact) :
    f ∈ (maintain carrier old edit oldIndex currentIndex oldKnown).known ↔
      SemiNaive.Reach currentIndex.outgoing (old.apply edit).seeds f := by
  let region := (identify carrier old edit oldIndex currentIndex).1
  have hr (f : Fact) : f ∈ oldKnown \ region ↔
      f ∉ region ∧ SemiNaive.Reach currentIndex.outgoing (old.apply edit).seeds f := by
    rw [Finset.mem_sdiff, hKnown]
    constructor
    · rintro ⟨hold, hOut⟩
      exact ⟨hOut, (outside_region hOld hCurrent oldIndex currentIndex hOut).1 hold⟩
    · rintro ⟨hOut, hcurrent⟩
      exact ⟨(outside_region hOld hCurrent oldIndex currentIndex hOut).2 hcurrent, hOut⟩
  exact repair_exact currentIndex (oldKnown \ region) region hr f

/-- Given the previous exact table, incremental repair equals a fresh full
computation on the edited snapshot. -/
theorem maintain_eq_saturate {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges)
    (hOld : Fits carrier old) (hCurrent : Fits carrier (old.apply edit)) :
    (maintain carrier old edit oldIndex currentIndex
      (Table.saturate (transfer oldIndex.outgoing) old.seeds carrier).known).known =
        (Table.saturate (transfer currentIndex.outgoing) (old.apply edit).seeds carrier).known := by
  ext f
  exact (maintain_reach oldIndex currentIndex hOld hCurrent
    (SemiNaive.unary_saturate_iff_reach (snapshot_closed hOld oldIndex)) f).trans
      (SemiNaive.unary_saturate_iff_reach (snapshot_closed hCurrent currentIndex) f).symm

theorem maintain_work {carrier : Finset Fact} {old : Snapshot Fact} {edit : Edit Fact}
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges)
    (hOld : Fits carrier old) (hCurrent : Fits carrier (old.apply edit)) (oldKnown : Finset Fact) :
    let report := maintain carrier old edit oldIndex currentIndex oldKnown
    report.work.identifyOldRows = report.affected.card ∧
      report.work.identifyCurrentRows = report.affected.card ∧
      report.work.repairIncomingRows = report.affected.card ∧
      report.work.repairOutgoingRows = report.rebuilt.card ∧
      report.rebuilt ⊆ report.affected ∧ report.affected ⊆ carrier := by
  have hImpact := identification_closed hOld hCurrent oldIndex currentIndex
  have hIdentify := saturateCounted_work hImpact
  let region := (identify carrier old edit oldIndex currentIndex).1
  let retained := oldKnown \ region
  have hRepair := repair_closed currentIndex retained region
  have hRebuild := saturateCounted_work hRepair
  have hKnown := (Table.saturate_least hImpact).2 hImpact
  have hRepaired := (Table.saturate_least hRepair).2 hRepair
  refine ⟨hIdentify, hIdentify, rfl, hRebuild, ?_, ?_⟩
  · simpa only [maintain, region, retained, saturateCounted_facts] using hRepaired
  · simpa only [maintain, identify, saturateCounted_facts] using hKnown

/-- Both output deltas come from the affected region. The old table's
retained portion is carried over verbatim. -/
theorem maintain_deltas (carrier : Finset Fact) (old : Snapshot Fact) (edit : Edit Fact)
    (oldIndex : Index old.edges) (currentIndex : Index (old.apply edit).edges) (oldKnown : Finset Fact) :
    let report := maintain carrier old edit oldIndex currentIndex oldKnown
    report.known \ oldKnown = report.rebuilt \ oldKnown ∧
      oldKnown \ report.known = (oldKnown ∩ report.affected) \ report.rebuilt := by
  let report := maintain carrier old edit oldIndex currentIndex oldKnown
  have hkeep : report.retained = oldKnown \ report.affected := rfl
  change report.known \ oldKnown = report.rebuilt \ oldKnown ∧
    oldKnown \ report.known = (oldKnown ∩ report.affected) \ report.rebuilt
  rw [Report.known, hkeep]
  constructor <;> ext f <;>
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] <;> tauto

private def runExample (carrier : Finset Nat) (old : Snapshot Nat) (edit : Edit Nat) : Report Nat :=
  let before := Index.ofEdges old.edges
  let after := Index.ofEdges (old.apply edit).edges
  let known := (Table.saturate (transfer before.outgoing) old.seeds carrier).known
  maintain carrier old edit before after known

private def removeCycleSeed : Report Nat :=
  runExample {0, 1, 3, 4} ⟨{0, 3}, {(0, 1), (1, 0), (3, 4)}⟩ ⟨∅, {0}, ∅, ∅⟩

#guard removeCycleSeed.affected == {0, 1}
#guard removeCycleSeed.retained == {3, 4}
#guard removeCycleSeed.rebuilt == ∅
#guard removeCycleSeed.known == {3, 4}
#guard removeCycleSeed.work == ⟨2, 2, 2, 0⟩

private def keepAlternativeSupport : Report Nat :=
  runExample {0, 1, 2, 3} ⟨{0, 2}, {(0, 1), (2, 1), (1, 3)}⟩ ⟨∅, ∅, ∅, {(0, 1)}⟩

#guard keepAlternativeSupport.retained == {0, 2}
#guard keepAlternativeSupport.rebuilt == {1, 3}
#guard keepAlternativeSupport.work == ⟨2, 2, 2, 2⟩

private def addSupport : Report Nat :=
  runExample {0, 1, 2, 3, 4} ⟨{0}, {(0, 1), (3, 4)}⟩ ⟨{3}, ∅, {(1, 2), (2, 3)}, ∅⟩

#guard addSupport.affected == {2, 3, 4}
#guard addSupport.retained == {0, 1}
#guard addSupport.rebuilt == {2, 3, 4}
#guard addSupport.known == {0, 1, 2, 3, 4}

private def noopEdit : Report Nat :=
  runExample {0, 1} ⟨{0}, {(0, 1)}⟩ ⟨{0}, {0}, {(0, 1)}, {(0, 1)}⟩

#guard noopEdit.known == {0, 1}
#guard noopEdit.work == ⟨0, 0, 0, 0⟩

end RwLog.Optimized.RevisionClosure
