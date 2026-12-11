import RwLog.Optimized.Table
import RwLog.SpanLayer.Bridge
import RwLog.SpanLayer.Derives

/-!
# Boolean productivity and certified empty recursion

The analysis tracks whether a finite proof shape could produce an answer at
each definition. It abstracts away constraints and matching. A false result
excludes every real derivation, while a true result leaves evaluation open.
-/

namespace RwLog.Optimized.Productivity

/-- Positive Boolean equations over the source syntax. -/
def possible (flags : Name → Bool) : Rel → Bool
  | .zero => false
  | .span _ => true
  | .or a b => possible flags a || possible flags b
  | .seq a b | .and a b => possible flags a && possible flags b
  | .conv a => possible flags a
  | .call n => flags n

theorem possible_mono {f g : Name → Bool} (h : ∀ n, f n = true → g n = true)
    (q : Rel) : possible f q = true → possible g q = true := by
  induction q with
  | zero | span _ => exact id
  | or _ _ ha hb =>
    simp only [possible, Bool.or_eq_true]
    exact Or.imp ha hb
  | seq _ _ ha hb | and _ _ ha hb =>
    simp only [possible, Bool.and_eq_true]
    exact And.imp ha hb
  | conv _ ha => exact ha
  | call n => exact h n

/-- Only flags for calls mentioned in the expression affect productivity. -/
theorem possible_congr (q : Rel) {f g : Name → Bool}
    (h : ∀ n ∈ q.calls, f n = g n) : possible f q = possible g q := by
  induction q with
  | zero | span _ => rfl
  | or a b ha hb | seq a b ha hb | and a b ha hb =>
    simp only [possible]
    rw [ha (fun n hn => h n (List.mem_append_left _ hn)),
      hb (fun n hn => h n (List.mem_append_right _ hn))]
  | conv _ ha => exact ha h
  | call n => exact h n (by simp [RelOf.calls])

/-- A checked upper assignment contains every name whose actual body may
produce under this assignment. -/
def Upper (P : Program) (flags : Name → Bool) : Prop :=
  ∀ n, possible flags (P.body n) = true → flags n = true

theorem derives_possible {P : Program} {flags : Name → Bool}
    (hupper : Upper P flags) {q : Rel} {s : Span} (h : Derives P q s) :
    possible flags q = true := by
  induction h with
  | span _ => rfl
  | orl _ ha => simp [possible, ha]
  | orr _ hb => simp [possible, hb]
  | seq _ _ _ ha hb | and _ _ _ ha hb => simp [possible, ha, hb]
  | conv _ ha => exact ha
  | call _ ha => exact hupper _ ha

theorem no_derives_of_upper {P : Program} {flags : Name → Bool}
    (hupper : Upper P flags) {q : Rel} (hfalse : possible flags q = false) (s : Span) :
    ¬ Derives P q s := by
  intro h
  have htrue := derives_possible hupper h
  simp [hfalse] at htrue

/-- False under a checked upper assignment is a ground-pair impossibility
certificate, without a well-formedness hypothesis or a search-depth bound. -/
theorem empty_of_upper {P : Program} {flags : Name → Bool}
    (hupper : Upper P flags) {q : Rel} (hfalse : possible flags q = false) :
    P.pairs q = ∅ := by
  rw [ProgramOf.pairs, ProgramOf.semAt_eq, sem_eq_derivable]
  ext p
  simp only [GRel.at, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hproof, _⟩
  obtain ⟨s, hs, _⟩ := mem_derivable.mp hproof
  exact no_derives_of_upper hupper hfalse s hs

/-- The finite domain uses the actual program names. Body lookup retains
source order even when a name occurs more than once. -/
def declared (P : Program) : Finset Name := (P.defs.map Prod.fst).toFinset

theorem body_eq_zero_of_not_declared {P : Program} {n : Name} (h : n ∉ declared P) :
    P.body n = .zero := by
  have hn : n ∉ P.defs.map Prod.fst := by simpa [declared] using h
  have hlookup : P.defs.lookup n = none := by
    apply List.lookup_eq_none_iff.mpr
    intro d hd
    have hne : n ≠ d.1 := fun he => hn (he.symm ▸ List.mem_map_of_mem (f := Prod.fst) hd)
    simpa using hne
  simp [ProgramOf.body, hlookup]

/-- Finite certificate check over the declared equations. -/
def checkUpper (P : Program) (flags : Name → Bool) : Bool :=
  (P.defs.map Prod.fst).all (fun n => !possible flags (P.body n) || flags n)

theorem checkUpper_correct (P : Program) (flags : Name → Bool) :
    checkUpper P flags = true ↔ Upper P flags := by
  unfold checkUpper Upper
  rw [List.all_eq_true]
  constructor
  · intro hc n hn
    by_cases hd : n ∈ declared P
    · have hp := hc n (by simpa [declared] using hd)
      simpa [hn] using hp
    · simp [body_eq_zero_of_not_declared hd, possible] at hn
  · intro hu n _
    cases h : possible flags (P.body n) with
    | false => simp
    | true => simpa using hu n h

/-- Verify an externally supplied finite equation certificate and query
refutation before accepting an empty result. -/
def checkEmpty (P : Program) (flags : Name → Bool) (q : Rel) : Bool :=
  checkUpper P flags && !possible flags q

theorem checkEmpty_sound {P : Program} {flags : Name → Bool} {q : Rel}
    (h : checkEmpty P flags q = true) : P.pairs q = ∅ := by
  obtain ⟨hu, hq⟩ := Bool.and_eq_true_iff.mp h
  exact empty_of_upper ((checkUpper_correct P flags).mp hu) (by simpa using hq)

/-- A finite set supplies a Boolean assignment with absent names false. -/
def assignment (facts : Finset Name) (n : Name) : Bool := decide (n ∈ facts)

private theorem assignment_mono {old new : Finset Name} (h : old ⊆ new) (n : Name) :
    assignment old n = true → assignment new n = true := by
  simpa [assignment] using (fun hn : n ∈ old => h hn)

private def enabled (P : Program) (facts : Finset Name) : Finset Name :=
  (declared P).filter (fun n => possible (assignment facts) (P.body n) = true)

private theorem enabled_mono (P : Program) {a b : Finset Name} (h : a ⊆ b) :
    enabled P a ⊆ enabled P b := by
  intro n hn
  obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hd, possible_mono (assignment_mono h) _ hp⟩

/-- A body can become newly enabled only if it mentions some new name. -/
def affected (fresh : Finset Name) (q : Rel) : Bool :=
  q.calls.any (assignment fresh)

private theorem unaffected_possible (old fresh : Finset Name) (q : Rel)
    (hf : affected fresh q = false) :
    possible (assignment (old ∪ fresh)) q = possible (assignment old) q := by
  apply possible_congr
  intro n hn
  have hnf := List.any_eq_false.mp hf n hn
  simp [assignment, Finset.mem_union, show n ∉ fresh by simpa [assignment] using hnf]

private def enabledDelta (P : Program) (old fresh : Finset Name) : Finset Name :=
  (declared P).filter
    (fun n => affected fresh (P.body n) && possible (assignment (old ∪ fresh)) (P.body n) = true)

private theorem enabledDelta_exact (P : Program) (old fresh : Finset Name) :
    enabled P (old ∪ fresh) = enabled P old ∪ enabledDelta P old fresh := by
  ext n
  simp only [enabled, enabledDelta, Finset.mem_union, Finset.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨hd, hp⟩
    cases ha : affected fresh (P.body n) with
    | true => exact Or.inr ⟨hd, rfl, hp⟩
    | false => exact Or.inl ⟨hd, unaffected_possible old fresh _ ha ▸ hp⟩
  · rintro (⟨hd, hp⟩ | ⟨hd, _, hp⟩)
    · exact ⟨hd, possible_mono (assignment_mono Finset.subset_union_left) _ hp⟩
    · exact ⟨hd, hp⟩

/-- The transfer reevaluates affected bodies. The declared definitions are
the finite carrier for its table. -/
def transfer (P : Program) : SemiNaive Name where
  full := enabled P
  delta := enabledDelta P
  mono := enabled_mono P
  exact_delta := enabledDelta_exact P

private theorem carrier_closed (P : Program) : Table.Closed (transfer P) ∅ (declared P) := by
  refine ⟨Finset.empty_subset _, ?_⟩
  exact Finset.filter_subset _ _

/-- The least assignment computed by finite positive propagation. -/
def infer (P : Program) : Finset Name :=
  (Table.saturate (transfer P) ∅ (declared P)).known

theorem infer_stable (P : Program) : enabled P (infer P) = infer P := by
  simpa [infer, transfer] using Table.saturate_fixed (carrier_closed P)

theorem infer_upper (P : Program) : Upper P (assignment (infer P)) := by
  intro n hp
  by_cases hd : n ∈ declared P
  · have hn : n ∈ enabled P (infer P) := Finset.mem_filter.mpr ⟨hd, hp⟩
    rw [infer_stable P] at hn
    simpa [assignment] using hn
  · simp [body_eq_zero_of_not_declared hd, possible] at hp

/-- Every upper assignment contains the inferred productive names. -/
theorem infer_least_upper (P : Program) {flags : Name → Bool} (hupper : Upper P flags)
    {n : Name} (hn : n ∈ infer P) : flags n = true := by
  let candidate := (declared P).filter (fun k => flags k = true)
  have hm : ∀ k, assignment candidate k = true → flags k = true := by
    intro k hk
    have hmem : k ∈ candidate := by simpa [assignment] using hk
    exact (Finset.mem_filter.mp hmem).2
  have hc : Table.Closed (transfer P) ∅ candidate := by
    refine ⟨Finset.empty_subset _, ?_⟩
    intro k hk
    obtain ⟨hd, hp⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hd, hupper k (possible_mono hm _ hp)⟩
  have hn' := (Table.saturate_least (carrier_closed P)).2 hc hn
  exact (Finset.mem_filter.mp hn').2

theorem infer_no_false_rejection {P : Program} {q : Rel} {s : Span}
    (h : Derives P q s) : possible (assignment (infer P)) q = true :=
  derives_possible (infer_upper P) h

/-- An unseeded component represented as a standalone program remains
empty. A seeded component must be checked with its seed-bearing equations. -/
theorem infer_unseeded {P : Program}
    (h : ∀ n ∈ declared P, possible (assignment ∅) (P.body n) = false) :
    infer P = ∅ := by
  apply Table.saturate_unseeded (carrier_closed P)
  ext n
  simp only [transfer, enabled, Finset.mem_filter, Finset.notMem_empty, iff_false]
  rintro ⟨hd, hp⟩
  simp [h n hd] at hp

/-- Check a query against the completed abstract table. -/
def rejects (P : Program) (q : Rel) : Bool :=
  !possible (assignment (infer P)) q

theorem rejects_empty {P : Program} {q : Rel} (h : rejects P q = true) :
    P.pairs q = ∅ := by
  apply empty_of_upper (infer_upper P)
  simpa [rejects] using h

/-- Saturation discovers every refutation expressible by an upper Boolean
assignment. Matching and source constraints may give additional refutations. -/
theorem rejects_iff_upper (P : Program) (q : Rel) :
    rejects P q = true ↔ ∃ flags, Upper P flags ∧ possible flags q = false := by
  constructor
  · intro h
    exact ⟨assignment (infer P), infer_upper P, by simpa [rejects] using h⟩
  · rintro ⟨flags, hu, hq⟩
    cases h : possible (assignment (infer P)) q with
    | false => simp [rejects, h]
    | true =>
      have hm : ∀ n, assignment (infer P) n = true → flags n = true := by
        intro n hn
        exact infer_least_upper P hu (by simpa [assignment] using hn)
      have hp := possible_mono hm q h
      simp [hq] at hp

/-- A two-node cycle whose only alternatives are calls to each other is
rejected even when the program has other productive definitions. -/
theorem rejects_mutual_cycle {P : Program} {left right : Name}
    (hl : P.body left = .call right) (hr : P.body right = .call left) :
    rejects P (.call left) = true ∧ rejects P (.call right) = true := by
  let flags : Name → Bool := fun n => decide (n ≠ left ∧ n ≠ right)
  have hfl : flags left = false := by simp [flags]
  have hfr : flags right = false := by simp [flags]
  have hupper : Upper P flags := by
    intro n hn
    by_cases hnl : n = left
    · subst n
      simp [hl, possible, hfr] at hn
    · by_cases hnr : n = right
      · subst n
        simp [hr, possible, hfl] at hn
      · simp [flags, hnl, hnr]
  have hnProducer {n : Name} (hf : flags n = false) : n ∉ infer P := by
    intro hm
    have hp := infer_least_upper P hupper hm
    simp [hf] at hp
  exact ⟨by simp [rejects, possible, assignment, hnProducer hfl],
    by simp [rejects, possible, assignment, hnProducer hfr]⟩

private def mutualCycle : Program := ⟨[("p", .call "q"), ("q", .call "p")], []⟩

/-- The unseeded equations `p = q` and `q = p` both complete empty. -/
theorem mutualCycle_empty :
    mutualCycle.pairs (.call "p") = ∅ ∧ mutualCycle.pairs (.call "q") = ∅ :=
  ⟨rejects_empty (by decide), rejects_empty (by decide)⟩

private def recursiveSeed : Program :=
  ⟨[("p", .or (.call "p") (.span ⟨.sym "z", .sym "z", []⟩))], []⟩

/-- A recursive equation with a productive alternative is retained. -/
theorem seeded_cycle_open : rejects recursiveSeed (.call "p") = false := by decide

end RwLog.Optimized.Productivity
