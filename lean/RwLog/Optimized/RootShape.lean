import RwLog.Optimized.Productivity
import RwLog.Optimized.EpochTrace

/-!
# Constructor and arity bounds for recursive relations

The analysis tracks pairs of root classes. A class is either a tracked
constructor and arity or the single class of untracked roots. Composition
keeps the same middle class and converse swaps the two classes. Constraints
and arguments are ignored here, so a surviving class makes no existence
claim.
-/

namespace RwLog.Optimized.RootShape

abbrev Key := Sym × Nat
abbrev Cell := Option Key
abbrev Edge := Cell × Cell
abbrev Mask := Finset Edge
abbrev Fact := Name × Edge

/-- Inspect only the left application spine. -/
def head {V : Type} : Term V → Option Key
  | .var _ => none
  | .sym f => some (f, 0)
  | .app t _ => (head t).map fun (f, n) => (f, n + 1)

theorem head_bind {V W : Type} (t : Term V) (σ : V → Term W) {key : Key}
    (h : head t = some key) : head (t.bind σ) = some key := by
  induction t generalizing key with
  | var _ => simp [head] at h
  | sym f => simpa [head] using h
  | app l r ih _ =>
      cases hl : head l with
      | none => simp [head, hl] at h
      | some k =>
          have hb := ih hl
          simpa [head, hl, hb] using h

def classOf (tracked : Finset Key) (key : Key) : Cell :=
  if key ∈ tracked then some key else none

def classify (tracked : Finset Key) (t : GTerm) : Cell :=
  (head t).bind (classOf tracked)

def cells (tracked : Finset Key) : Finset Cell :=
  insert none (tracked.image some)

theorem classOf_mem (tracked : Finset Key) (key : Key) :
    classOf tracked key ∈ cells tracked := by
  by_cases h : key ∈ tracked <;> simp [classOf, cells, h]

theorem classify_mem (tracked : Finset Key) (t : GTerm) :
    classify tracked t ∈ cells tracked := by
  cases h : head t with
  | none => simp [classify, h, cells]
  | some k => simpa [classify, h] using classOf_mem tracked k

def pattern (tracked : Finset Key) (term : Pat) : Finset Cell :=
  match head term with
  | none => cells tracked
  | some key => {classOf tracked key}

theorem pattern_mem (tracked : Finset Key) (term : Pat) (σ : Nat → GTerm) :
    classify tracked (term.bind σ) ∈ pattern tracked term := by
  cases h : head term with
  | none => simpa [pattern, h] using classify_mem tracked (term.bind σ)
  | some k => simp [pattern, classify, h, head_bind term σ h]

theorem pattern_subset (tracked : Finset Key) (term : Pat) :
    pattern tracked term ⊆ cells tracked := by
  intro c hc
  cases h : head term with
  | none => simpa [pattern, h] using hc
  | some k =>
    simp [pattern, h] at hc
    exact hc ▸ classOf_mem tracked k

def edges (tracked : Finset Key) : Mask :=
  (cells tracked) ×ˢ (cells tracked)

def join (left right : Mask) : Mask :=
  (((left ×ˢ right).filter fun p => p.1.2 = p.2.1)).image fun p => (p.1.1, p.2.2)

theorem mem_join {left right : Mask} {x z : Cell} :
    (x, z) ∈ join left right ↔ ∃ y, (x, y) ∈ left ∧ (y, z) ∈ right := by
  simp only [join, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨x', y⟩, ⟨y', z'⟩⟩, ⟨⟨hl, hr⟩, hy⟩, he⟩
    change y = y' at hy
    subst y'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨y, hl, hr⟩
  · rintro ⟨y, hl, hr⟩
    exact ⟨((x, y), (y, z)), ⟨⟨hl, hr⟩, rfl⟩, rfl⟩

def evaluate (tracked : Finset Key) (env : Name → Mask) : Rel → Mask
  | .zero => ∅
  | .span s => (pattern tracked s.l) ×ˢ (pattern tracked s.r)
  | .or a b => evaluate tracked env a ∪ evaluate tracked env b
  | .and a b => evaluate tracked env a ∩ evaluate tracked env b
  | .seq a b => join (evaluate tracked env a) (evaluate tracked env b)
  | .conv a => (evaluate tracked env a).image Prod.swap
  | .call n => env n

theorem evaluate_mono (tracked : Finset Key) {a b : Name → Mask}
    (h : ∀ n, a n ⊆ b n) (q : Rel) : evaluate tracked a q ⊆ evaluate tracked b q := by
  induction q with
  | zero | span => exact fun _ hp => hp
  | call n => exact h n
  | or _ _ hl hr => exact Finset.union_subset_union hl hr
  | and _ _ hl hr => exact Finset.inter_subset_inter hl hr
  | seq _ _ hl hr =>
    rintro ⟨x, z⟩ hp
    obtain ⟨y, hx, hz⟩ := mem_join.mp hp
    exact mem_join.mpr ⟨y, hl hx, hr hz⟩
  | conv _ ih => exact Finset.image_subset_image ih

theorem evaluate_congr (tracked : Finset Key) (q : Rel) {a b : Name → Mask}
    (h : ∀ n ∈ q.calls, a n = b n) : evaluate tracked a q = evaluate tracked b q := by
  induction q with
  | zero | span => rfl
  | call n => exact h n (by simp [RelOf.calls])
  | or l r hl hr | and l r hl hr | seq l r hl hr =>
    simp only [evaluate]
    rw [hl (fun n hn => h n (List.mem_append_left _ hn)),
      hr (fun n hn => h n (List.mem_append_right _ hn))]
  | conv _ ih => simp only [evaluate, ih h]

theorem evaluate_subset (tracked : Finset Key) {env : Name → Mask}
    (h : ∀ n, env n ⊆ edges tracked) (q : Rel) :
    evaluate tracked env q ⊆ edges tracked := by
  induction q with
  | zero => exact Finset.empty_subset _
  | span s =>
    intro p hp
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨pattern_subset _ _ hl, pattern_subset _ _ hr⟩
  | call n => exact h n
  | or _ _ hl hr => exact Finset.union_subset hl hr
  | and _ _ hl _ => exact Finset.inter_subset_left.trans hl
  | seq _ _ hl hr =>
    rintro ⟨x, z⟩ hp
    obtain ⟨_, hx, hz⟩ := mem_join.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hl hx)).1,
      (Finset.mem_product.mp (hr hz)).2⟩
  | conv a ih =>
    intro p hp
    change p ∈ (evaluate tracked env a).image Prod.swap at hp
    obtain ⟨⟨x, z⟩, hsource, hswap⟩ := Finset.mem_image.mp hp
    rw [← hswap]
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp (ih hsource)
    exact Finset.mem_product.mpr ⟨hz, hx⟩

def abstract (tracked : Finset Key) (p : GTerm × GTerm) : Edge :=
  (classify tracked p.1, classify tracked p.2)

def concretize (tracked : Finset Key) (mask : Mask) : PRel :=
  {p | abstract tracked p ∈ mask}

/-- The bounds simulate the ground semantics in any fixed interpretation. -/
theorem denote_subset (tracked : Finset Key) (M : Interp)
    {sem : Name → PRel} {env : Name → Mask}
    (h : ∀ n, sem n ⊆ concretize tracked (env n)) (q : Rel) :
    denoteAt M sem q ⊆ concretize tracked (evaluate tracked env q) := by
  induction q with
  | zero => exact Set.empty_subset _
  | span s =>
    rintro ⟨x, z⟩ ⟨σ, rfl, rfl, _⟩
    exact Finset.mem_product.mpr ⟨pattern_mem _ _ _, pattern_mem _ _ _⟩
  | call n => exact h n
  | or _ _ hl hr =>
    rintro p (hp | hp)
    · exact Finset.mem_union_left _ (hl hp)
    · exact Finset.mem_union_right _ (hr hp)
  | and _ _ hl hr =>
    rintro p ⟨hleft, hright⟩
    exact Finset.mem_inter.mpr ⟨hl hleft, hr hright⟩
  | seq _ _ hl hr =>
    rintro ⟨x, z⟩ ⟨y, hx, hz⟩
    exact mem_join.mpr ⟨classify tracked y, hl hx, hr hz⟩
  | conv _ ih =>
    rintro ⟨x, z⟩ hp
    exact Finset.mem_image.mpr ⟨(classify tracked z, classify tracked x), ih hp, rfl⟩

/-- A closed bound for the recursive equations includes the least fixed point
of the source in its fixed sort interpretation. -/
theorem query_subset (P : Program) (tracked : Finset Key) {env : Name → Mask}
    (h : ∀ n, evaluate tracked env (P.body n) ⊆ env n) (q : Rel) :
    P.pairs q ⊆ concretize tracked (evaluate tracked env q) := by
  let upper : Name → PRel := fun n => concretize tracked (env n)
  have hstep : P.stepAt P.sorts.interp upper ≤ upper := by
    intro n p hp
    exact h n (denote_subset tracked _ (fun _ => Set.Subset.rfl) (P.body n) hp)
  exact denote_subset tracked _ (OrderHom.lfp_le _ hstep) q

def carrier (P : Program) (tracked : Finset Key) : Finset Fact :=
  (Productivity.declared P) ×ˢ edges tracked

def assignment (facts : Finset Fact) (n : Name) : Mask :=
  (facts.filter fun f => f.1 = n).image Prod.snd

@[simp] theorem mem_assignment {facts : Finset Fact} {n : Name} {e : Edge} :
    e ∈ assignment facts n ↔ (n, e) ∈ facts := by
  simp only [assignment, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨name, edge⟩, ⟨hf, rfl⟩, rfl⟩
    exact hf
  · intro hf
    exact ⟨(n, e), ⟨hf, rfl⟩, rfl⟩

private def collect (P : Program) (tracked : Finset Key) (names : Finset Name)
    (facts : Finset Fact) : Finset Fact :=
  names.biUnion fun n =>
    ((evaluate tracked (assignment facts) (P.body n) ∩ edges tracked).image fun e => (n, e))

private theorem mem_collect {P : Program} {tracked : Finset Key} {names : Finset Name}
    {facts : Finset Fact} {n : Name} {e : Edge} :
    (n, e) ∈ collect P tracked names facts ↔
      n ∈ names ∧ e ∈ edges tracked ∧ e ∈ evaluate tracked (assignment facts) (P.body n) := by
  simp only [collect, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hn, _, ⟨he, hc⟩, rfl, rfl⟩
    exact ⟨hn, hc, he⟩
  · rintro ⟨hn, hc, he⟩
    exact ⟨n, hn, e, ⟨he, hc⟩, rfl, rfl⟩

def enabled (P : Program) (tracked : Finset Key) (facts : Finset Fact) : Finset Fact :=
  collect P tracked (Productivity.declared P) facts

theorem mem_enabled {P : Program} {tracked : Finset Key} {facts : Finset Fact} {n : Name}
    {e : Edge} : (n, e) ∈ enabled P tracked facts ↔
      (n, e) ∈ carrier P tracked ∧ e ∈ evaluate tracked (assignment facts) (P.body n) := by
  simp only [enabled, mem_collect, carrier, Finset.mem_product, and_assoc]

theorem enabled_mono (P : Program) (tracked : Finset Key) {old new : Finset Fact}
    (h : old ⊆ new) : enabled P tracked old ⊆ enabled P tracked new := by
  rintro ⟨n, e⟩ hp
  obtain ⟨hc, he⟩ := mem_enabled.mp hp
  refine mem_enabled.mpr ⟨hc, evaluate_mono tracked ?_ _ he⟩
  intro k a ha
  exact mem_assignment.mpr (h (mem_assignment.mp ha))

def changedNames (fresh : Finset Fact) : Finset Name := fresh.image Prod.fst

/-- A generation wakes only definitions that read a changed name. -/
def affected (names : Finset Name) (q : Rel) : Bool :=
  q.calls.any fun n => decide (n ∈ names)

theorem unaffected (tracked : Finset Key) (old fresh : Finset Fact) (q : Rel)
    (h : affected (changedNames fresh) q = false) :
    evaluate tracked (assignment (old ∪ fresh)) q = evaluate tracked (assignment old) q := by
  apply evaluate_congr
  intro n hn
  have hnot : n ∉ changedNames fresh := fun hm =>
    (List.any_eq_false.mp h n hn) (decide_eq_true hm)
  ext edge
  simp only [mem_assignment, Finset.mem_union]
  exact or_iff_left_of_imp (fun he => False.elim (hnot (Finset.mem_image_of_mem Prod.fst he)))

def delta (P : Program) (tracked : Finset Key) (old fresh : Finset Fact) : Finset Fact :=
  let names := changedNames fresh
  collect P tracked ((Productivity.declared P).filter fun n => affected names (P.body n))
    (old ∪ fresh)

theorem enabled_delta (P : Program) (tracked : Finset Key) (old fresh : Finset Fact) :
    enabled P tracked (old ∪ fresh) = enabled P tracked old ∪ delta P tracked old fresh := by
  ext ⟨n, e⟩
  simp only [mem_enabled, delta, mem_collect, Finset.mem_filter, Finset.mem_union, carrier,
    Finset.mem_product]
  constructor
  · rintro ⟨⟨hn, hc⟩, he⟩
    cases h : affected (changedNames fresh) (P.body n) with
    | false => exact Or.inl ⟨⟨hn, hc⟩, unaffected tracked old fresh _ h ▸ he⟩
    | true => exact Or.inr ⟨⟨hn, rfl⟩, hc, he⟩
  · rintro (⟨⟨hn, hc⟩, he⟩ | ⟨⟨hn, _⟩, hc, he⟩)
    · refine ⟨⟨hn, hc⟩, evaluate_mono tracked ?_ _ he⟩
      intro k a ha
      exact mem_assignment.mpr (Finset.mem_union_left _ (mem_assignment.mp ha))
    · exact ⟨⟨hn, hc⟩, he⟩

def transfer (P : Program) (tracked : Finset Key) : SemiNaive Fact where
  full := enabled P tracked
  delta := delta P tracked
  mono := enabled_mono P tracked
  exact_delta := enabled_delta P tracked

theorem carrier_closed (P : Program) (tracked : Finset Key) :
    Table.Closed (transfer P tracked) ∅ (carrier P tracked) := by
  refine ⟨Finset.empty_subset _, ?_⟩
  rintro ⟨n, e⟩ hp
  exact (mem_enabled.mp hp).1

/-- At most one generation per (definition, root-class pair). -/
def infer (P : Program) (tracked : Finset Key) : Finset Fact :=
  (Table.saturate (transfer P tracked) ∅ (carrier P tracked)).known

theorem infer_stable (P : Program) (tracked : Finset Key) :
    enabled P tracked (infer P tracked) = infer P tracked := by
  simpa [infer, transfer] using Table.saturate_fixed (carrier_closed P tracked)

theorem infer_bounded (P : Program) (tracked : Finset Key) :
    infer P tracked ⊆ carrier P tracked :=
  (Table.saturate_least (carrier_closed P tracked)).2 (carrier_closed P tracked)

theorem infer_is_upper (P : Program) (tracked : Finset Key) (n : Name) :
    evaluate tracked (assignment (infer P tracked)) (P.body n) ⊆ assignment (infer P tracked) n := by
  intro edge h
  have henv (k : Name) : assignment (infer P tracked) k ⊆ edges tracked :=
    fun _ ha => (Finset.mem_product.mp (infer_bounded P tracked (mem_assignment.mp ha))).2
  by_cases hn : n ∈ Productivity.declared P
  · have hc : (n, edge) ∈ carrier P tracked :=
      Finset.mem_product.mpr ⟨hn, evaluate_subset tracked henv _ h⟩
    have he : (n, edge) ∈ enabled P tracked (infer P tracked) := mem_enabled.mpr ⟨hc, h⟩
    exact mem_assignment.mpr (infer_stable P tracked ▸ he)
  · simp [Productivity.body_eq_zero_of_not_declared hn, evaluate] at h

def queryMask (P : Program) (tracked : Finset Key) (q : Rel) : Mask :=
  evaluate tracked (assignment (infer P tracked)) q

theorem queryMask_sound (P : Program) (tracked : Finset Key) (q : Rel) :
    P.pairs q ⊆ concretize tracked (queryMask P tracked q) :=
  query_subset P tracked (infer_is_upper P tracked) q

/-- Test a restriction expressed as allowed endpoint root classes. -/
def rejects (P : Program) (tracked : Finset Key) (q : Rel) (allowed : Mask) : Bool :=
  decide (queryMask P tracked q ∩ allowed = ∅)

theorem rejects_sound {P : Program} {tracked : Finset Key} {q : Rel} {allowed : Mask}
    (h : rejects P tracked q allowed = true) :
    P.pairs q ∩ concretize tracked allowed = ∅ := by
  have hempty : queryMask P tracked q ∩ allowed = ∅ := of_decide_eq_true h
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨hq, hr⟩
  have hm := Finset.mem_inter.mpr ⟨queryMask_sound P tracked q hq, hr⟩
  rw [hempty] at hm
  exact Finset.notMem_empty _ hm

theorem rejects_whole_query {P : Program} {tracked : Finset Key} {q : Rel}
    (h : rejects P tracked q (edges tracked) = true) : P.pairs q = ∅ := by
  have hall : concretize tracked (edges tracked) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    exact Finset.mem_product.mpr ⟨classify_mem _ _, classify_mem _ _⟩
  simpa [hall] using rejects_sound h

private def roots (q : Rel) : List Key :=
  q.spans.flatMap fun s => [head s.l, head s.r].filterMap id

/-- Distinguish every root key directly tested by an endpoint, with one
remaining class for the open signature. -/
def trackedRoots (P : Program) (q : Rel) : Finset Key :=
  (roots q ++ P.defs.flatMap fun d => roots d.2).toFinset

def rejectQuery (P : Program) (q : Rel) : Bool :=
  let tracked := trackedRoots P q
  rejects P tracked q (edges tracked)

theorem rejectQuery_sound {P : Program} {q : Rel} (h : rejectQuery P q = true) :
    P.pairs q = ∅ :=
  rejects_whole_query h

/-- Cap the number of abstract facts before building the carrier. -/
def factBound (P : Program) (tracked : Finset Key) : Nat :=
  P.defs.length * (tracked.card + 1) ^ 2

theorem carrier_card_le (P : Program) (tracked : Finset Key) :
    (carrier P tracked).card ≤ factBound P tracked := by
  have hnames : (Productivity.declared P).card ≤ P.defs.length := by
    simpa [Productivity.declared] using (List.toFinset_card_le (P.defs.map Prod.fst))
  have hcells : (cells tracked).card ≤ tracked.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  simp only [carrier, edges, factBound, Finset.card_product, pow_two]
  exact Nat.mul_le_mul hnames (Nat.mul_le_mul hcells hcells)

def tryReject (maxFacts : Nat) (P : Program) (q : Rel) : Bool :=
  let tracked := trackedRoots P q
  if factBound P tracked ≤ maxFacts then rejects P tracked q (edges tracked) else false

theorem tryReject_sound {maxFacts : Nat} {P : Program} {q : Rel}
    (h : tryReject maxFacts P q = true) : P.pairs q = ∅ := by
  by_cases hb : factBound P (trackedRoots P q) ≤ maxFacts
  · exact rejects_whole_query (by simpa [tryReject, hb] using h)
  · simp [tryReject, hb] at h

inductive State where
  | initial (program : Program) (query : Rel)
  | general (state : EpochTrace.runtime.State)

def step (maxFacts : Nat) : State → StepOf Span State
  | .initial P q =>
    if tryReject maxFacts P q then .done []
    else .emit [] (.general (EpochTrace.runtime.init P q))
  | .general state =>
    match EpochTrace.runtime.step state with
    | .emit answers next => .emit answers (.general next)
    | .done answers => .done answers

/-- A checked first action can refute a query before required general service.
The fact cap counts abstract facts. -/
abbrev runtime (maxFacts : Nat) : Runtime where
  Ans := Span
  State := State
  init := State.initial
  step := step maxFacts

private theorem run_general (maxFacts : Nat) (state : EpochTrace.runtime.State) (n : Nat) :
    (runtime maxFacts).run (.general state) n = EpochTrace.runtime.run state n := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih =>
    rw [Runtime.run, Runtime.run]
    cases h : EpochTrace.step state <;> simp [step, h, ih]

theorem run_initial (maxFacts : Nat) (P : Program) (q : Rel) (n : Nat) :
    (runtime maxFacts).run (.initial P q) (n + 1) =
      if tryReject maxFacts P q then ([], some [])
      else EpochTrace.runtime.run (EpochTrace.runtime.init P q) n := by
  rw [Runtime.run]
  cases h : tryReject maxFacts P q <;> simp [step, h, run_general]

theorem sound (maxFacts : Nat) : (runtime maxFacts).Sound := by
  intro P q hw n a ha
  cases n with
  | zero => simp [Runtime.emitted, Runtime.run] at ha
  | succ n =>
    unfold Runtime.emitted at ha
    rw [run_initial] at ha
    split at ha
    · exact False.elim (List.not_mem_nil ha)
    · exact EpochTrace.sound P q hw n a ha

theorem coversDerivable (maxFacts : Nat) : (runtime maxFacts).CoversDerivable := by
  intro P q hw s hs
  cases h : tryReject maxFacts P q with
  | true =>
    refine ⟨0, fun p hp => ?_⟩
    have hpair := mem_pairs_iff_derives.mpr ⟨s, hs, hp⟩
    rw [tryReject_sound h] at hpair
    exact False.elim hpair
  | false =>
    obtain ⟨n, hn⟩ := EpochTrace.coversDerivable P q hw s hs
    refine ⟨n + 1, ?_⟩
    simpa only [Runtime.emittedPairs, Runtime.emitted, run_initial, h, Bool.false_eq_true,
      ite_false] using hn

theorem final_eq_pairs {maxFacts : Nat} {P : Program} {q : Rel} (hw : P.WellFormed q)
    {n : Nat} {answers : List Span}
    (h : (runtime maxFacts).final ((runtime maxFacts).init P q) n = some answers) :
    Answer.pairs P.sorts.interp answers = P.pairs q ∧
      (runtime maxFacts).emittedPairs P q n = P.pairs q := by
  cases n with
  | zero => simp [Runtime.final, Runtime.run] at h
  | succ n =>
    unfold Runtime.final at h
    rw [run_initial] at h
    simp only [Runtime.emittedPairs, Runtime.emitted, run_initial]
    cases hr : tryReject maxFacts P q with
    | true =>
      simp only [hr, ite_true] at h ⊢
      obtain rfl := Option.some.inj h
      simp [Answer.pairs, tryReject_sound hr]
    | false =>
      simp only [hr, Bool.false_eq_true, ite_false] at h ⊢
      have hh : EpochTrace.runtime.Halts (EpochTrace.runtime.init P q) n := by
        simp [Runtime.Halts, Runtime.final, h]
      have hemitted := EpochTrace.runtime.emittedPairs_eq_of_halts EpochTrace.honestExhaustion hw hh
      exact ⟨(EpochTrace.final_pairs_eq_emitted hw h).trans hemitted, hemitted⟩

theorem preserves_reference_completion (maxFacts : Nat) {P : Program} {q : Rel}
    (h : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    (runtime maxFacts).Terminates P q := by
  obtain ⟨n, hn⟩ := (EpochTrace.terminates_iff_reference P q).mp h
  refine ⟨n + 1, ?_⟩
  simp only [Runtime.Halts, Runtime.final, run_initial]
  split
  · rfl
  · exact hn

theorem allEmittedPairs_eq_reference (maxFacts : Nat) {P : Program} {q : Rel}
    (hw : P.WellFormed q) :
    (runtime maxFacts).allEmittedPairs P q = EpochTrace.runtime.allEmittedPairs P q := by
  rw [(runtime maxFacts).allEmittedPairs_eq (sound maxFacts) (coversDerivable maxFacts) hw,
    EpochTrace.allEmittedPairs_eq_pairs hw]

private def atom (f : Sym) : Pat := .sym f
private def unary (f : Sym) : Pat := .app (.sym f) (.var 0)

private def recursiveRoots : Program :=
  { defs := [("step", .or (.rw (unary "f") (unary "g")) (.call "step"))], sorts := [] }

private def badComposition : Rel :=
  .seq (.call "step") (.rw (atom "g") (atom "out"))

-- The definition is productive, but `g` and `g(_)` cannot be the same witness.
#guard Productivity.possible (fun _ => true) badComposition
#guard rejectQuery recursiveRoots badComposition
#guard !rejectQuery recursiveRoots (.seq (.call "step") (.rw (unary "g") (atom "out")))
#guard !rejectQuery recursiveRoots (.seq (.call "step") (.rw (.var 0) (atom "out")))
#guard !rejectQuery recursiveRoots (.and (.call "step") (.conv (.rw (unary "g") (unary "f"))))
#guard ((runtime 100).final ((runtime 100).init recursiveRoots badComposition) 1).isSome
#guard !((runtime 0).final ((runtime 0).init recursiveRoots badComposition) 1).isSome

end RwLog.Optimized.RootShape
