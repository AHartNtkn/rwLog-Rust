import RwLog.Optimized.ClosureLinearization
import RwLog.Optimized.FiniteJoinPlan

/-!
# Finite source closure with two recursive premises

The checked fragment is `r = seed ∪ (r ; r)` for a ground finite seed.
Each round evaluates the three new-premise blocks of the binary transfer.
The table keeps facts in two disjoint generations, which both bounds
completion and assigns each ordered candidate pair to one round.
-/

namespace RwLog.Optimized.NonlinearClosure

open FiniteJoinPlan (readRows readRows_denote GroundRows rowPairs)
open ClosureLinearization (binaryBody nonemptyClosure seed_subset closure_comp_subset)

abbrev Fact := Closure.GroundPair

/-- One finite composition candidate. Unequal middle terms yield no fact. -/
def composeCandidate (left right : Fact) : Finset Fact :=
  if left.2 = right.1 then {(left.1, right.2)} else ∅

def transfer : SemiNaive Fact := SemiNaive.binary composeCandidate

private def asRelation (facts : Finset Fact) : PRel := {p | p ∈ facts}

theorem full_exact (facts : Finset Fact) (pair : Fact) :
    pair ∈ transfer.full facts ↔ pair ∈ (asRelation facts).comp (asRelation facts) := by
  change pair ∈ SemiNaive.join composeCandidate facts facts ↔ _
  constructor
  · intro h
    obtain ⟨left, hl, hRight⟩ := Finset.mem_biUnion.mp h
    obtain ⟨right, hr, hp⟩ := Finset.mem_biUnion.mp hRight
    by_cases he : left.2 = right.1
    · have hp' : pair = (left.1, right.2) := by simpa [composeCandidate, he] using hp
      rcases left with ⟨x, y⟩
      rcases right with ⟨u, z⟩
      change y = u at he
      subst u
      subst pair
      exact ⟨y, hl, hr⟩
    · simp [composeCandidate, he] at hp
  · rintro ⟨middle, hl, hr⟩
    exact Finset.mem_biUnion.mpr ⟨(pair.1, middle), hl,
      Finset.mem_biUnion.mpr ⟨(middle, pair.2), hr, by simp [composeCandidate]⟩⟩

/-- Every output uses two endpoints already present in the seed carrier. -/
def vertices (seed : Finset Fact) : Finset GTerm := seed.image Prod.fst ∪ seed.image Prod.snd

def carrier (seed : Finset Fact) : Finset Fact := vertices seed ×ˢ vertices seed

def slots (seed : Finset Fact) : Nat := (vertices seed).card * (vertices seed).card

@[simp] theorem carrier_card (seed : Finset Fact) : (carrier seed).card = slots seed := by
  simp [carrier, slots]

theorem carrier_closed (seed : Finset Fact) : Table.Closed transfer seed (carrier seed) := by
  constructor
  · intro p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
  · intro p hp
    obtain ⟨_, hl, hr⟩ := (full_exact _ _).mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hl).1, (Finset.mem_product.mp hr).2⟩

/-- Read a direct call whose declared recursive arm uses that same relation
in both ordered composition positions. -/
def recognize (P : Program) (query : Rel) : Option GroundRows :=
  match query with
  | .call name =>
    match P.body name with
    | .or seed (.seq (.call l) (.call r)) =>
      if l = name ∧ r = name then readRows seed else none
    | _ => none
  | _ => none

def Recognized (P : Program) (query : Rel) (rows : GroundRows) : Prop :=
  ∃ key seed, query = .call key ∧ P.body key = binaryBody key seed ∧ readRows seed = some rows

theorem recognize_exact (P : Program) (query : Rel) (rows : GroundRows) :
    recognize P query = some rows ↔ Recognized P query rows := by
  constructor
  · intro h
    cases query <;> try contradiction
    case call key =>
      change (match P.body key with
        | .or seed (.seq (.call l) (.call r)) => if l = key ∧ r = key then readRows seed else none
        | _ => none) = some rows at h
      generalize hBody : P.body key = body at h
      cases body <;> try contradiction
      case or seed step =>
        cases step <;> try contradiction
        case seq l r =>
          cases l <;> cases r <;> try contradiction
          case call.call left right =>
            by_cases he : left = key ∧ right = key
            · obtain ⟨hl, hr⟩ := he
              subst left
              subst right
              exact ⟨key, seed, rfl, hBody, by simpa using h⟩
            · simp [he] at h
  · rintro ⟨key, seed, rfl, hb, hs⟩
    simp [recognize, hb, binaryBody, hs]

/-- The source's own least fixed point is the closure of the ground seeds.
The source equation has two uses of the recursive relation. -/
theorem source_exact {P : Program} {query : Rel} {rows : GroundRows}
    (h : Recognized P query rows) : P.pairs query = nonemptyClosure (asRelation rows.toFinset) := by
  obtain ⟨key, seed, rfl, hBody, hRows⟩ := h
  let M := P.sorts.interp
  let base := asRelation rows.toFinset
  have hBase : rowPairs rows = base := by
    ext p
    simp [rowPairs, base, asRelation]
  have hDenote (ρ : Name → PRel) : denoteAt M ρ (P.body key) = base ∪ (ρ key).comp (ρ key) := by
    rw [hBody]
    simp only [binaryBody, denoteAt, readRows_denote hRows, hBase]
  have hFixed : P.meaningAt M key = base ∪ (P.meaningAt M key).comp (P.meaningAt M key) :=
    (P.meaningAt_eq M key).trans (hDenote _)
  change P.meaningAt M key = nonemptyClosure base
  apply le_antisymm
  · classical
    let candidate : Name → PRel := fun name => if name = key then nonemptyClosure base else Set.univ
    have hClosed : P.stepAt M candidate ≤ candidate := by
      intro name p hp
      by_cases he : name = key
      · subst name
        change p ∈ denoteAt M candidate (P.body key) at hp
        rw [hDenote] at hp
        have hKey : candidate key = nonemptyClosure base := ite_eq_left rfl
        rw [hKey] at hp ⊢
        exact hp.elim (fun he => seed_subset base he) (fun he => closure_comp_subset base he)
      · have hName : candidate name = Set.univ := ite_eq_right he
        rw [hName]
        exact Set.mem_univ _
    have hk : candidate key = nonemptyClosure base := ite_eq_left rfl
    rw [← hk]
    exact OrderHom.lfp_le _ hClosed key
  · have hSeeds : base ⊆ P.meaningAt M key := by rw [hFixed]; exact Set.subset_union_left
    rintro ⟨x, y⟩ (hp : Relation.TransGen (fun a b => (a, b) ∈ base) x y)
    induction hp with
    | single hs => exact hSeeds hs
    | tail _ hedge ih =>
      rw [hFixed]
      exact Or.inr ⟨_, ih, hSeeds hedge⟩

private theorem into_closed {seed facts : Finset Fact} (h : Table.Closed transfer seed facts)
    {p : Fact} (hp : p ∈ nonemptyClosure (asRelation seed)) : p ∈ facts := by
  rcases p with ⟨x, y⟩
  change Relation.TransGen (fun a b => (a, b) ∈ asRelation seed) x y at hp
  induction hp with
  | single hs => exact h.1 hs
  | tail _ he ih => exact h.2 ((full_exact _ _).mpr ⟨_, ih, h.1 he⟩)

theorem sound {seed : Finset Fact} {state : Table Fact} (h : Table.Invariant transfer seed state) :
    asRelation state.known ⊆ nonemptyClosure (asRelation seed) := by
  classical
  let exactFacts := (carrier seed).filter (fun p => p ∈ nonemptyClosure (asRelation seed))
  have keep : exactFacts ⊆ carrier seed := Finset.filter_subset _ _
  have hc := carrier_closed seed
  have hExact : Table.Closed transfer seed exactFacts := by
    constructor
    · intro p hp
      exact Finset.mem_filter.mpr ⟨hc.1 hp, seed_subset _ hp⟩
    · intro p hp
      have hInside := hc.2 (transfer.mono keep hp)
      obtain ⟨m, hLeft, hRight⟩ := (full_exact _ _).mp hp
      exact Finset.mem_filter.mpr ⟨hInside, closure_comp_subset _
        ⟨m, (Finset.mem_filter.mp hLeft).2, (Finset.mem_filter.mp hRight).2⟩⟩
  intro p hp
  exact (Finset.mem_filter.mp (h.least hExact hp)).2

theorem exact_of_done {seed : Finset Fact} {state : Table Fact}
    (h : Table.Invariant transfer seed state) (hDone : state.pending = ∅) :
    asRelation state.known = nonemptyClosure (asRelation seed) :=
  Set.Subset.antisymm (sound h) (fun _ hp => into_closed (h.closed_of_done hDone) hp)

abbrev Candidate := Fact × Fact

/-- Every candidate, including unequal middle terms, has an ordered pair
of premise identities. The two positions can use the same fact. -/
def candidates (state : Table Fact) : Finset Candidate :=
  changedPairs state.processed state.pending state.processed state.pending

def candidateCount (state : Table Fact) : Nat :=
  state.pending.card * state.processed.card + state.processed.card * state.pending.card +
    state.pending.card * state.pending.card

theorem candidates_exact {state : Table Fact} (h : Disjoint state.processed state.pending) :
    candidates state = (state.known ×ˢ state.known) \ (state.processed ×ˢ state.processed) :=
  changedPairs_exact _ _ _ _ h h

theorem candidates_card {state : Table Fact} (h : Disjoint state.processed state.pending) :
    (candidates state).card = candidateCount state := changedPairs_card h h

private theorem processed_mono (state : Table Fact) (fuel : Nat) :
    state.processed ⊆ (state.run transfer fuel).processed := by
  induction fuel generalizing state with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    rw [Table.run]
    split
    · exact Finset.Subset.rfl
    · have hStep : state.processed ⊆ (state.advance transfer).processed := Finset.subset_union_left
      exact hStep.trans (ih (state.advance transfer))

/-- A candidate of the current round cannot be checked by a later round
of the same table. The completed round moves both premises to processed. -/
theorem candidates_disjoint_later {seed : Finset Fact} {state : Table Fact}
    (h : Table.Invariant transfer seed state) (fuel : Nat) :
    Disjoint (candidates state) (candidates ((state.advance transfer).run transfer fuel)) := by
  rw [candidates_exact h.disjoint, candidates_exact (h.advance.run fuel).disjoint]
  apply Finset.disjoint_left.mpr
  intro pair before after
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp (Finset.mem_sdiff.mp before).1
  have hm := processed_mono (state.advance transfer) fuel
  exact (Finset.mem_sdiff.mp after).2 (Finset.mem_product.mpr ⟨hm hl, hm hr⟩)

private theorem one_round_work {state : Table Fact} (h : Disjoint state.processed state.pending) :
    candidateCount state + state.processed.card * state.processed.card =
      (state.advance transfer).processed.card * (state.advance transfer).processed.card := by
  rw [← candidates_card h, candidates_exact h]
  have hsubset : state.processed ×ˢ state.processed ⊆ state.known ×ˢ state.known := by
    intro pair hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_union_left _ hl, Finset.mem_union_left _ hr⟩
  simpa only [Table.advance, Finset.card_product] using Finset.card_sdiff_add_card_eq_card hsubset

structure Run where
  table : Table Fact
  rounds : Nat
  attempts : Nat

/-- Process at most the requested number of complete generations. -/
def run : Nat → Table Fact → Run
  | 0, state => ⟨state, 0, 0⟩
  | fuel + 1, state =>
    if state.pending = ∅ then ⟨state, 0, 0⟩ else
      let next := run fuel (state.advance transfer)
      ⟨next.table, next.rounds + 1, candidateCount state + next.attempts⟩

theorem run_table (fuel : Nat) (state : Table Fact) : (run fuel state).table = state.run transfer fuel := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    by_cases he : state.pending = ∅
    · simp [run, Table.run, he]
    · simpa [run, Table.run, he] using ih (state.advance transfer)

theorem run_rounds (fuel : Nat) (state : Table Fact) : (run fuel state).rounds ≤ fuel := by
  induction fuel generalizing state with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    unfold run
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

/-- Work telescopes to the number of newly processed ordered pairs. -/
theorem run_work {seed : Finset Fact} {state : Table Fact} (h : Table.Invariant transfer seed state)
    (fuel : Nat) : (run fuel state).attempts + state.processed.card * state.processed.card =
      (run fuel state).table.processed.card * (run fuel state).table.processed.card := by
  induction fuel generalizing state with
  | zero => simp [run]
  | succ fuel ih =>
    unfold run
    split
    · simp
    · have hStep := one_round_work h.disjoint
      have hRest := ih h.advance
      dsimp only
      omega

inductive Outcome where
  | Unsupported
  | CapacityLimit
  | Pending (rows : GroundRows) (state : Run)
  | Complete (rows : GroundRows) (state : Run)

/-- Check the carrier bound before starting table saturation. A pending
result retains the exact table and its next generation for resumption. -/
def tryRun (P : Program) (query : Rel) (capacity fuel : Nat) : Outcome :=
  match recognize P query with
  | none => .Unsupported
  | some rows =>
    let seed := rows.toFinset
    if slots seed > capacity then .CapacityLimit else
      let state := run fuel (Table.initial transfer seed)
      if state.table.pending = ∅ then .Complete rows state else .Pending rows state

/-- The counted prefix was produced on the checked source and carrier. -/
def RunAt (P : Program) (query : Rel) (capacity fuel : Nat) (state : Run) : Prop :=
  ∃ rows, recognize P query = some rows ∧ slots rows.toFinset ≤ capacity ∧
    state = run fuel (Table.initial transfer rows.toFinset)

theorem RunAt.rounds {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) : state.rounds ≤ fuel := by
  obtain ⟨_, _, _, rfl⟩ := h
  exact run_rounds _ _

theorem RunAt.source_sound {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) : asRelation state.table.known ⊆ P.pairs query := by
  obtain ⟨rows, hre, _, rfl⟩ := h
  rw [run_table, source_exact ((recognize_exact _ _ _).mp hre)]
  exact sound ((Table.initial_invariant transfer rows.toFinset).run fuel)

theorem RunAt.attempts {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) : state.attempts ≤ capacity * capacity := by
  obtain ⟨rows, _, hCapacity, rfl⟩ := h
  let seed := rows.toFinset
  have hInitial := Table.initial_invariant transfer seed
  have hInv := hInitial.run fuel
  have hw := run_work hInitial fuel
  rw [run_table] at hw
  have hKnown := hInv.least (carrier_closed seed)
  have hInside : (Table.run transfer fuel (Table.initial transfer seed)).processed ⊆ carrier seed :=
    Finset.subset_union_left.trans hKnown
  have hCard := Finset.card_le_card hInside
  rw [carrier_card] at hCard
  have hs : (run fuel (Table.initial transfer seed)).attempts =
      (Table.run transfer fuel (Table.initial transfer seed)).processed.card *
        (Table.run transfer fuel (Table.initial transfer seed)).processed.card := by
    simpa only [Table.initial, Finset.card_empty, Nat.zero_mul, Nat.add_zero] using hw
  rw [hs]
  exact Nat.mul_le_mul (hCard.trans hCapacity) (hCard.trans hCapacity)

theorem RunAt.exact {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) (hDone : state.table.pending = ∅) :
    asRelation state.table.known = P.pairs query := by
  obtain ⟨rows, hre, _, rfl⟩ := h
  rw [run_table] at hDone ⊢
  rw [source_exact ((recognize_exact _ _ _).mp hre)]
  exact exact_of_done ((Table.initial_invariant transfer rows.toFinset).run fuel) hDone

theorem RunAt.done_of_credit {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) (hFuel : capacity ≤ fuel) : state.table.pending = ∅ := by
  obtain ⟨rows, _, hCapacity, rfl⟩ := h
  rw [run_table]
  exact Table.run_done_of_budget (Table.initial_invariant transfer rows.toFinset) (carrier_closed rows.toFinset) fuel
    (by simpa only [carrier_card, Table.initial, Finset.card_empty, Nat.zero_add] using hCapacity.trans hFuel)

/-- Resumption continues the retained generations with the same binary
transfer and the same checked source relation. -/
theorem RunAt.resume_sound {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) (additional : Nat) :
    asRelation (run additional state.table).table.known ⊆ P.pairs query := by
  obtain ⟨rows, hre, _, rfl⟩ := h
  rw [run_table, run_table, source_exact ((recognize_exact _ _ _).mp hre)]
  exact sound (((Table.initial_invariant transfer rows.toFinset).run fuel).run additional)

private def orderedVertices (rows : GroundRows) : List GTerm :=
  (rows.map Prod.fst ++ rows.map Prod.snd).eraseDups

private theorem mem_orderedVertices (rows : GroundRows) (vertex : GTerm) :
    vertex ∈ orderedVertices rows ↔ vertex ∈ vertices rows.toFinset := by
  simp [orderedVertices, vertices, List.mem_map, Finset.mem_image]

/-- Enumerate only the table's known pairs on the ordered seed carrier. -/
def report (rows : GroundRows) (state : Run) : List Span :=
  FiniteJoinPlan.report ((orderedVertices rows).product (orderedVertices rows) |>.filter
    (fun pair => decide (pair ∈ state.table.known)))

theorem report_pairs (M : Interp) (rows : GroundRows) (state : Run)
    (hInside : state.table.known ⊆ carrier rows.toFinset) :
    Answer.pairs M (report rows state) = asRelation state.table.known := by
  unfold report
  rw [FiniteJoinPlan.report_exact]
  ext ⟨left, right⟩
  simp only [rowPairs, Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, asRelation]
  refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
  obtain ⟨hl, hr⟩ := Finset.mem_product.mp (hInside hp)
  exact List.mem_product.mpr ⟨(mem_orderedVertices rows left).mpr hl, (mem_orderedVertices rows right).mpr hr⟩

theorem RunAt.within {P : Program} {query : Rel} {capacity fuel : Nat} {state : Run}
    (h : RunAt P query capacity fuel state) {rows : GroundRows} (hRows : recognize P query = some rows) :
    state.table.known ⊆ carrier rows.toFinset := by
  obtain ⟨prior, hPrior, _, rfl⟩ := h
  have he := Option.some.inj (hPrior.symm.trans hRows)
  subst prior
  rw [run_table]
  exact ((Table.initial_invariant transfer rows.toFinset).run fuel).least (carrier_closed _)

def OutcomeAt (P : Program) (query : Rel) (capacity fuel : Nat) : Outcome → Prop
  | .Unsupported => recognize P query = none
  | .CapacityLimit => ∃ rows, recognize P query = some rows ∧ capacity < slots rows.toFinset
  | .Pending rows state => recognize P query = some rows ∧ RunAt P query capacity fuel state ∧ state.table.pending ≠ ∅
  | .Complete rows state => recognize P query = some rows ∧ RunAt P query capacity fuel state ∧ state.table.pending = ∅ ∧
    Answer.pairs P.sorts.interp (report rows state) = P.pairs query

theorem tryRun_spec (P : Program) (query : Rel) (capacity fuel : Nat) :
    OutcomeAt P query capacity fuel (tryRun P query capacity fuel) := by
  unfold tryRun
  cases hRead : recognize P query with
  | none => exact hRead
  | some rows =>
    dsimp only
    split
    · rename_i hCap
      exact ⟨rows, hRead, hCap⟩
    · rename_i hCap
      let state := run fuel (Table.initial transfer rows.toFinset)
      have hAt : RunAt P query capacity fuel state := ⟨rows, hRead, Nat.le_of_not_gt hCap, rfl⟩
      split
      · rename_i hDone
        exact ⟨hRead, hAt, hDone, (report_pairs _ _ _ (hAt.within hRead)).trans (hAt.exact hDone)⟩
      · rename_i hOpen
        exact ⟨hRead, hAt, hOpen⟩

/-- The carrier slot allowance also suffices as a bound on the number
of full delta generations, independently of the order of deductions. -/
theorem tryRun_complete (P : Program) (query : Rel) (capacity : Nat) (rows : GroundRows)
    (hRead : recognize P query = some rows) (hCap : slots rows.toFinset ≤ capacity) :
    ∃ state, tryRun P query capacity capacity = .Complete rows state ∧
      Answer.pairs P.sorts.interp (report rows state) = P.pairs query := by
  let state := run capacity (Table.initial transfer rows.toFinset)
  have hAt : RunAt P query capacity capacity state := ⟨rows, hRead, hCap, rfl⟩
  have hDone := hAt.done_of_credit (Nat.le_refl _)
  refine ⟨state, ?_, (report_pairs _ _ _ (hAt.within hRead)).trans (hAt.exact hDone)⟩
  simp [tryRun, hRead, not_lt_of_ge hCap, state, hDone]

private theorem readRows_groundRelation (rows : GroundRows) :
    readRows (Closure.groundRelation rows) = some rows := by
  induction rows with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨l, r⟩
    simp [Closure.groundRelation, readRows, ih]

/-- The chain family exercises directed composition of two recursive calls. -/
def chainRows (edges : Nat) : GroundRows :=
  (List.range edges).map fun i => (.sym (toString i), .sym (toString (i + 1)))

def chainProgram (edges : Nat) : Program :=
  ⟨[("chain", binaryBody "chain" (Closure.groundRelation (chainRows edges)))], []⟩

theorem recognize_chain (edges : Nat) : recognize (chainProgram edges) (.call "chain") = some (chainRows edges) := by
  simp [recognize, chainProgram, ProgramOf.body, binaryBody, readRows_groundRelation]

-- Both premises of the first deduction are new. The second round owns
-- the remaining five ordered pairs and certifies the closed table.
#guard match tryRun (chainProgram 2) (.call "chain") 9 1 with
  | .Pending _ s => s.table.known.card == 3 && s.table.pending.card == 1 && s.attempts == 4
  | _ => false
#guard match tryRun (chainProgram 2) (.call "chain") 9 9 with
  | .Complete _ s => s.table.known.card == 3 && s.rounds == 2 && s.attempts == 9
  | _ => false

end RwLog.Optimized.NonlinearClosure
