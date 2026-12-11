import RwLog.Runtime.PlanSemantics
import RwLog.Runtime.SchedulerInvariant

/-!
A trace supplies the denotation of retained rows and witnesses that its
pending work covers each finite prefix. These are proof obligations on the
Rust observations. The results below use no evaluator in Lean.
-/

namespace RwLog.Runtime.DecodedPlan

open Optimized

variable (plan : DecodedPlan)

/-- Membership in the least demand closure of the root. Multiple reader
roles may use the same node, including a recursive back edge. -/
inductive Demanded : Nat → Prop where
  | root : Demanded plan.root
  | call {pc target left right : Nat} :
      Demanded pc → plan.nodes[pc]? = some (.call target left right) → Demanded target
  | choiceLeft {pc left right : Nat} :
      Demanded pc → plan.nodes[pc]? = some (.choice left right) → Demanded left
  | choiceRight {pc left right : Nat} :
      Demanded pc → plan.nodes[pc]? = some (.choice left right) → Demanded right
  | bothLeft {pc left right : Nat} :
      Demanded pc → plan.nodes[pc]? = some (.both left right) → Demanded left
  | bothRight {pc left right : Nat} :
      Demanded pc → plan.nodes[pc]? = some (.both left right) → Demanded right
  | hide {pc count body : Nat} :
      Demanded pc → plan.nodes[pc]? = some (.hide count body) → Demanded body

abbrev Facts := Nat → Assignment → Prop

/-- The completed effects of servicing a whole finite row snapshot.
Sound joins, projections and call materialization may publish a stronger
row or find an already retained duplicate covering the same assignments. -/
structure CoversStep (M : Interp) (before after : Facts) : Prop where
  unit : ∀ {pc σ}, plan.Demanded pc → plan.nodes[pc]? = some .unit → after pc σ
  equation : ∀ {pc l r σ}, plan.Demanded pc → plan.nodes[pc]? = some (.equation l r) →
    l.bind σ = r.bind σ → after pc σ
  domain : ∀ {pc constraint σ}, plan.Demanded pc → plan.nodes[pc]? = some (.domain constraint) →
    constraint.bind σ ∈ M → after pc σ
  choiceLeft : ∀ {pc left right σ}, plan.Demanded pc → plan.nodes[pc]? = some (.choice left right) →
    before left σ → after pc σ
  choiceRight : ∀ {pc left right σ}, plan.Demanded pc → plan.nodes[pc]? = some (.choice left right) →
    before right σ → after pc σ
  both : ∀ {pc left right σ}, plan.Demanded pc → plan.nodes[pc]? = some (.both left right) →
    before left σ → before right σ → after pc σ
  hide : ∀ {pc count body σ} {χ : Fin count → GTerm}, plan.Demanded pc →
    plan.nodes[pc]? = some (.hide count body) → before body (σ.enter χ) → after pc σ
  call : ∀ {pc target left right σ τ}, plan.Demanded pc →
    plan.nodes[pc]? = some (.call target left right) → τ 0 = σ left → τ 1 = σ right →
    before target τ → after pc σ

/-- A finite observation of any earlier rows eventually has all consequences
of one checked rule application. Later rows stay available when a reader
has already subscribed or registers after those rows were published. -/
structure Progress (M : Interp) (observed : Nat → Facts) : Prop where
  grows : ∀ {first last}, first ≤ last → ∀ {pc σ}, observed first pc σ → observed last pc σ
  effects : ∀ first, ∃ last, first ≤ last ∧ plan.CoversStep M (observed first) (observed last)

variable {M : Interp} {observed : Nat → Facts}

private theorem encoded_covered_of_calls (progress : plan.Progress M observed)
    (ρ : Name → PRel)
    (calls : ∀ pc name left right, plan.Demanded pc →
      plan.nodes[pc]? = some (.call (plan.body name) left right) →
      ∃ fuel, ∀ σ, (σ left, σ right) ∈ ρ name → observed fuel pc σ)
    {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g) (needed : plan.Demanded pc) :
    ∃ fuel, ∀ σ, g.holds M ρ σ → observed fuel pc σ := by
  induction encoded with
  | empty _ => exact ⟨0, fun _ h => False.elim h⟩
  | unit read =>
    obtain ⟨fuel, _, service⟩ := progress.effects 0
    exact ⟨fuel, fun _ _ => service.unit needed read⟩
  | equation read =>
    obtain ⟨fuel, _, service⟩ := progress.effects 0
    exact ⟨fuel, fun _ equality => service.equation needed read equality⟩
  | domain read =>
    obtain ⟨fuel, _, service⟩ := progress.effects 0
    exact ⟨fuel, fun _ constraint => service.domain needed read constraint⟩
  | call read => exact calls _ _ _ _ needed read
  | choice read _ _ ihl ihr =>
    obtain ⟨first, coverL⟩ := ihl (.choiceLeft needed read)
    obtain ⟨second, coverR⟩ := ihr (.choiceRight needed read)
    obtain ⟨fuel, _, service⟩ := progress.effects (max first second)
    refine ⟨fuel, fun σ holds => ?_⟩
    rcases holds with hl | hr
    · exact service.choiceLeft needed read (progress.grows (Nat.le_max_left _ _) (coverL σ hl))
    · exact service.choiceRight needed read (progress.grows (Nat.le_max_right _ _) (coverR σ hr))
  | both read _ _ ihl ihr =>
    obtain ⟨first, coverL⟩ := ihl (.bothLeft needed read)
    obtain ⟨second, coverR⟩ := ihr (.bothRight needed read)
    obtain ⟨fuel, _, service⟩ := progress.effects (max first second)
    refine ⟨fuel, fun σ holds => ?_⟩
    exact service.both needed read (progress.grows (Nat.le_max_left _ _) (coverL σ holds.1))
      (progress.grows (Nat.le_max_right _ _) (coverR σ holds.2))
  | hide read _ ih =>
    obtain ⟨first, cover⟩ := ih (.hide needed read)
    obtain ⟨fuel, _, service⟩ := progress.effects first
    refine ⟨fuel, ?_⟩
    rintro σ ⟨χ, holds⟩
    exact service.hide needed read (cover (σ.enter χ) holds)

/-- A single finite prefix covers all assignments to a finite graph stage.
The bound does not depend on the existential or ground values of an answer. -/
theorem encoded_stage_covered {P : Program} (progress : plan.Progress M observed)
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (depth : Nat) {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g) (needed : plan.Demanded pc) :
    ∃ fuel, ∀ σ, g.holds M (Inference.callStage P M depth) σ → observed fuel pc σ := by
  induction depth generalizing pc g with
  | zero =>
    apply plan.encoded_covered_of_calls progress _ _ encoded needed
    intro pc name left right node read
    exact ⟨0, fun _ h => False.elim h⟩
  | succ depth ih =>
    apply plan.encoded_covered_of_calls progress _ _ encoded needed
    intro pc name left right node read
    obtain ⟨before, cover⟩ := ih (bodies name) (.call node read)
    obtain ⟨after, _, service⟩ := progress.effects before
    refine ⟨after, fun σ holds => ?_⟩
    change (σ left, σ right) ∈ denoteAt M (Inference.callStage P M depth) (P.body name) at holds
    rw [← compileGraph_paired M (Inference.callStage P M depth)] at holds
    obtain ⟨τ, hl, hr, root⟩ := holds
    exact service.call node read hl hr (cover τ root)

/-- Models the assignment relation obtained by interpreting all cumulative
retained rows at the query root. -/
def rootReport (rows : Facts) : PRel :=
  {pair | ∃ σ, σ 0 = pair.1 ∧ σ 1 = pair.2 ∧ rows plan.root σ}

/-- All published rows, including internal producers, have a finite
certificate of support in the instruction rules. -/
def Supported (M : Interp) (rows : Facts) : Prop :=
  ∀ pc σ, rows pc σ → ∃ depth, plan.DerivesWithin M depth pc σ

/-- A ready answer job certifies one rule consequence of retained operands.
A delayed job must retain the same evidence until it offers a row, proves
its denotation empty, or reports a resource error. -/
inductive Consequence (M : Interp) (rows : Facts) : Nat → Assignment → Prop where
  | unit {pc σ} :
      plan.nodes[pc]? = some .unit → Consequence M rows pc σ
  | equation {pc l r σ} :
      plan.nodes[pc]? = some (.equation l r) → l.bind σ = r.bind σ → Consequence M rows pc σ
  | domain {pc constraint σ} :
      plan.nodes[pc]? = some (.domain constraint) → constraint.bind σ ∈ M → Consequence M rows pc σ
  | choiceLeft {pc left right σ} :
      plan.nodes[pc]? = some (.choice left right) → rows left σ → Consequence M rows pc σ
  | choiceRight {pc left right σ} :
      plan.nodes[pc]? = some (.choice left right) → rows right σ → Consequence M rows pc σ
  | both {pc left right σ} :
      plan.nodes[pc]? = some (.both left right) → rows left σ → rows right σ → Consequence M rows pc σ
  | hide {pc count body σ} {χ : Fin count → GTerm} :
      plan.nodes[pc]? = some (.hide count body) → rows body (σ.enter χ) → Consequence M rows pc σ
  | call {pc target left right σ τ} :
      plan.nodes[pc]? = some (.call target left right) → τ 0 = σ left → τ 1 = σ right →
      rows target τ → Consequence M rows pc σ

theorem coversStep_of_consequences {before after : Facts}
    (applies : ∀ {pc σ}, plan.Demanded pc → plan.Consequence M before pc σ → after pc σ) :
    plan.CoversStep M before after where
  unit needed read := applies needed (.unit read)
  equation needed read equal := applies needed (.equation read equal)
  domain needed read holds := applies needed (.domain read holds)
  choiceLeft needed read available := applies needed (.choiceLeft read available)
  choiceRight needed read available := applies needed (.choiceRight read available)
  both needed read first second := applies needed (.both read first second)
  hide needed read available := applies needed (.hide read available)
  call needed read left right available := applies needed (.call read left right available)

/-- A finite collection of frozen reader, join, and kernel obligations can
witness a single prefix large enough for all their assignments. The chosen
horizon does not depend on assignments satisfying a particular row. -/
theorem progress_of_finite_obligations {Job : Type} (jobs : Nat → List Job) (effect : Job → Facts)
    (grows : ∀ {first last}, first ≤ last → ∀ {pc σ}, observed first pc σ → observed last pc σ)
    (covers : ∀ first pc σ, plan.Demanded pc →
      plan.Consequence M (observed first) pc σ → ∃ job ∈ jobs first, effect job pc σ)
    (serviced : ∀ first job, job ∈ jobs first →
      ∃ last, first ≤ last ∧ ∀ pc σ, effect job pc σ → observed last pc σ) :
    plan.Progress M observed := by
  refine ⟨grows, fun first => ?_⟩
  have common (pending : List Job) (within : ∀ job ∈ pending, job ∈ jobs first) :
      ∃ last, first ≤ last ∧ ∀ job ∈ pending, ∀ pc σ, effect job pc σ → observed last pc σ := by
    induction pending with
    | nil => exact ⟨first, Nat.le_refl _, by simp⟩
    | cons job rest ih =>
      obtain ⟨front, frontAfter, sawFront⟩ := serviced first job (within job List.mem_cons_self)
      obtain ⟨tail, _, sawTail⟩ := ih (fun j h => within j (List.mem_cons_of_mem _ h))
      refine ⟨max front tail, Nat.le_trans frontAfter (Nat.le_max_left _ _), ?_⟩
      intro j present pc σ observation
      rcases List.mem_cons.mp present with rfl | inTail
      · exact grows (Nat.le_max_left _ _) (sawFront pc σ observation)
      · exact grows (Nat.le_max_right _ _) (sawTail j inTail pc σ observation)
  obtain ⟨last, after, served⟩ := common (jobs first) (fun _ member => member)
  refine ⟨last, after, plan.coversStep_of_consequences (fun needed consequence => ?_)⟩
  obtain ⟨job, member, coversAssignment⟩ := covers first _ _ needed consequence
  exact served job member _ _ coversAssignment

private theorem raises_depth {depth pc : Nat} {σ : Assignment}
    (proof : plan.DerivesWithin M depth pc σ) :
    ∀ {larger}, depth ≤ larger → plan.DerivesWithin M larger pc σ := by
  induction proof with
  | unit read => intro _ _; exact .unit read
  | equation read h => intro _ _; exact .equation read h
  | domain read h => intro _ _; exact .domain read h
  | choiceLeft read _ ih => intro _ enough; exact .choiceLeft read (ih enough)
  | choiceRight read _ ih => intro _ enough; exact .choiceRight read (ih enough)
  | both read _ _ left right => intro _ enough; exact .both read (left enough) (right enough)
  | hide read _ ih => intro _ enough; exact .hide read (ih enough)
  | call read l r _ ih =>
    intro larger enough
    obtain ⟨earlier, rfl⟩ : ∃ n, larger = n + 1 := ⟨larger - 1, by omega⟩
    exact .call read l r (ih (by omega))

theorem consequence_supported {rows : Facts} (sound : plan.Supported M rows)
    {node : Nat} {σ : Assignment} (derived : plan.Consequence M rows node σ) :
    ∃ depth, plan.DerivesWithin M depth node σ := by
  cases derived with
  | unit read => exact ⟨0, .unit read⟩
  | equation read equal => exact ⟨0, .equation read equal⟩
  | domain read holds => exact ⟨0, .domain read holds⟩
  | choiceLeft read saw =>
    obtain ⟨depth, proof⟩ := sound _ _ saw
    exact ⟨depth, .choiceLeft read proof⟩
  | choiceRight read saw =>
    obtain ⟨depth, proof⟩ := sound _ _ saw
    exact ⟨depth, .choiceRight read proof⟩
  | both read first second =>
    obtain ⟨leftDepth, left⟩ := sound _ _ first
    obtain ⟨rightDepth, right⟩ := sound _ _ second
    exact ⟨max leftDepth rightDepth, .both read
      (plan.raises_depth left (Nat.le_max_left _ _)) (plan.raises_depth right (Nat.le_max_right _ _))⟩
  | hide read saw =>
    obtain ⟨depth, proof⟩ := sound _ _ saw
    exact ⟨depth, .hide read proof⟩
  | call read l r saw =>
    obtain ⟨depth, proof⟩ := sound _ _ saw
    exact ⟨depth + 1, .call read l r proof⟩

/-- The only added assignment facts come from the one checked row offered
by this publish action. Finding a duplicate adds no new facts. -/
theorem publication_preserves_supported {before after : Facts} {target : Nat}
    {row : Assignment → Prop} (sound : plan.Supported M before)
    (justified : ∀ σ, row σ → plan.Consequence M before target σ)
    (contents : ∀ node σ, after node σ → before node σ ∨ (node = target ∧ row σ)) :
    plan.Supported M after := by
  intro node σ fact
  rcases contents node σ fact with old | ⟨rfl, candidate⟩
  · exact sound node σ old
  · exact plan.consequence_supported sound (justified σ candidate)

private theorem callStage_below_meaning (program : Program) (M : Interp) (depth : Nat) :
    Inference.callStage program M depth ≤ program.meaningAt M := by
  induction depth with
  | zero => exact bot_le
  | succ depth ih =>
    change program.stepAt M (Inference.callStage program M depth) ≤ program.meaningAt M
    have closed : program.stepAt M (program.meaningAt M) = program.meaningAt M := OrderHom.map_lfp _
    rw [← closed]
    exact (program.stepAt M).monotone ih

theorem root_report_sound {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    {rows : Facts} (source : plan.Supported plan.sorts.interp rows) :
    plan.rootReport rows ⊆ P.pairs q := by
  rintro pair ⟨σ, hl, hr, hrow⟩
  obtain ⟨depth, support⟩ := source plan.root σ hrow
  have present : pair ∈ plan.pairsWithin depth plan.root := ⟨σ, hl, hr, support⟩
  rw [plan.root_stage_exact compiled] at present
  change pair ∈ denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) q
  rw [← compileGraph_paired]
  exact (compileGraph q).pairsAt_mono _ (callStage_below_meaning P P.sorts.interp depth) present

/-- A progress witness for the actual producer and consumer snapshots
covers all finite source derivations, including infinite symbolic spans. -/
theorem root_covers_stages {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    (progress : plan.Progress plan.sorts.interp observed) :
    Inference.CoversStages P q (fun fuel => plan.rootReport (observed fuel)) := by
  intro depth
  have bridge : plan.Progress P.sorts.interp observed := compiled.sorts_eq ▸ progress
  obtain ⟨fuel, cover⟩ := plan.encoded_stage_covered bridge compiled.bodies depth compiled.root .root
  refine ⟨fuel, ?_⟩
  rintro pair ⟨σ, hl, hr, holds⟩
  exact ⟨σ, hl, hr, cover σ holds⟩

theorem root_symbolic_coverage {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    (progress : plan.Progress plan.sorts.interp observed) {span : Span} (source : Derives P q span) :
    ∃ fuel, span.denAt P.sorts.interp ⊆ plan.rootReport (observed fuel) :=
  Inference.source_span_covered (plan.root_covers_stages compiled progress) source

theorem root_pinned_coverage {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    (progress : plan.Progress plan.sorts.interp observed) {span : Span} {n : Nat}
    (emitted : span ∈ EpochTrace.runtime.emitted (EpochTrace.runtime.init P q) n) :
    ∃ fuel, span.denAt P.sorts.interp ⊆ plan.rootReport (observed fuel) :=
  Inference.epoch_span_covered (plan.root_covers_stages compiled progress) emitted

theorem root_matches_epoch_reference {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    (wellFormed : P.WellFormed q) (progress : plan.Progress plan.sorts.interp observed)
    (sound : ∀ fuel, plan.Supported plan.sorts.interp (observed fuel)) :
    (⋃ fuel, plan.rootReport (observed fuel)) = EpochTrace.runtime.allEmittedPairs P q :=
  Inference.emitted_union_eq_epoch_reference wellFormed
    (fun fuel => plan.root_report_sound compiled (sound fuel)) (plan.root_covers_stages compiled progress)

/-- If the completion evidence discharges every applicable rule and retains
only witnessed rows, the final relational report is exact, even with cycles. -/
theorem completed_report_exact {P : Program} {q : Rel} (compiled : plan.SourceAt P q)
    {rows : Facts} (sound : plan.Supported plan.sorts.interp rows)
    (closed : plan.CoversStep plan.sorts.interp rows rows) :
    plan.rootReport rows = P.pairs q := by
  have stable : plan.Progress plan.sorts.interp (fun _ => rows) :=
    ⟨fun _ _ => id, fun n => ⟨n, Nat.le_refl n, closed⟩⟩
  have exactRun := Inference.emitted_union_eq_pairs (fun _ => plan.root_report_sound compiled sound)
    (plan.root_covers_stages compiled stable)
  simpa only [Set.iUnion_const] using exactRun

end RwLog.Runtime.DecodedPlan
