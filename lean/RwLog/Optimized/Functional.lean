import RwLog.Optimized.Graph

/-!
# Inferring functionality and totality for graph rewrites

A span determines its output whenever every output variable occurs on
the input. A bare input variable with no constraints supplies an output
on every input. These checks justify different graph transformations.
-/

namespace RwLog.Optimized.Functional

def IsFunctional (pairs : PRel) : Prop :=
  ∀ ⦃x y z : GTerm⦄, (x, y) ∈ pairs → (x, z) ∈ pairs → y = z

def IsTotal (pairs : PRel) : Prop := ∀ x, ∃ y, (x, y) ∈ pairs

private theorem assignments_agree (pat : Pat) (σ τ : Assignment) (h : pat.bind σ = pat.bind τ) :
    ∀ v ∈ pat.vars, σ v = τ v := by
  induction pat with
  | var u =>
    intro v hv
    simp only [Term.vars, List.mem_singleton] at hv
    subst v
    exact h
  | sym s =>
    simp [Term.vars]
  | app a b iha ihb =>
    obtain ⟨ha, hb⟩ := Term.app.inj h
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact iha ha _ hv
    · exact ihb hb _ hv

def checkSpan (span : Span) : Bool :=
  let input := span.l.vars
  span.r.vars.all (fun v => input.contains v)

theorem checkSpan_sound (M : Interp) {span : Span} (h : checkSpan span = true) :
    IsFunctional (span.denAt M) := by
  intro x y z hy hz
  obtain ⟨σ, hl, hr, _⟩ := hy
  obtain ⟨τ, hl', hr', _⟩ := hz
  have hvars : ∀ v ∈ span.r.vars, v ∈ span.l.vars := by
    simpa only [checkSpan, List.all_eq_true, List.contains_iff_mem] using h
  exact hr.trans ((Term.bind_congr (fun v hv => assignments_agree span.l σ τ
    (hl.symm.trans hl') v (hvars v hv))).trans hr'.symm)

def checkTotalSpan (span : Span) : Bool :=
  match span.l, span.c with
  | .var _, [] => true
  | _, _ => false

theorem checkTotalSpan_sound (M : Interp) {span : Span} (h : checkTotalSpan span = true) :
    IsTotal (span.denAt M) := by
  obtain ⟨left, right, constraints⟩ := span
  cases left with
  | sym f => simp [checkTotalSpan] at h
  | app a b => simp [checkTotalSpan] at h
  | var v =>
    cases constraints with
    | nil =>
      intro x
      let σ : Assignment := fun _ => x
      exact ⟨right.bind σ, σ, rfl, rfl, fun _ hc => (List.not_mem_nil hc).elim⟩
    | cons x xs => simp [checkTotalSpan] at h

def infer (P : Program) (name : Name) : Bool :=
  match P.body name with
  | .span span => checkSpan span
  | _ => false

def inferTotal (P : Program) (name : Name) : Bool :=
  match P.body name with
  | .span span => checkTotalSpan span
  | _ => false

theorem infer_sound (P : Program) (name : Name) (h : infer P name = true) :
    IsFunctional (P.meaningAt P.sorts.interp name) := by
  rw [P.meaningAt_eq]
  cases hb : P.body name <;> simp only [infer, hb] at h
  case span span => exact checkSpan_sound _ h
  all_goals contradiction

theorem inferTotal_sound (P : Program) (name : Name) (h : inferTotal P name = true) :
    IsTotal (P.meaningAt P.sorts.interp name) := by
  rw [P.meaningAt_eq]
  cases hb : P.body name <;> simp only [inferTotal, hb] at h
  case span span => exact checkTotalSpan_sound _ h
  all_goals contradiction

def fuse (functional : Name → Bool) (a b : Graph) : Graph :=
  match a, b with
  | .call n input y, .call m input' z =>
    if n = m ∧ input = input' ∧ functional n = true then
      .both a (.equation (.var y) (.var z))
    else .both a b
  | _, _ => .both a b

theorem fuse_exact (M : Interp) (ρ : Name → PRel) (functional : Name → Bool)
    (hfun : ∀ name, functional name = true → IsFunctional (ρ name))
    (a b : Graph) (σ : Assignment) :
    (fuse functional a b).holds M ρ σ ↔ (.both a b : Graph).holds M ρ σ := by
  cases a <;> cases b <;> try rfl
  rename_i n input y m input' z
  simp only [fuse]
  by_cases h : n = m ∧ input = input' ∧ functional n = true
  · rw [ite_eq_left h]
    obtain ⟨rfl, rfl, h⟩ := h
    change ((σ input, σ y) ∈ ρ n ∧ σ y = σ z) ↔
      ((σ input, σ y) ∈ ρ n ∧ (σ input, σ z) ∈ ρ n)
    exact ⟨fun ⟨hy, he⟩ => ⟨hy, he ▸ hy⟩, fun ⟨hy, hz⟩ => ⟨hy, hfun n h hy hz⟩⟩
  · rw [ite_eq_right h]

/-- Erase an existential output only if the call is total and the input
slot belongs to the parent scope. -/
def hideOutput (total : Name → Bool) (count : Nat) (body : Graph) : Graph :=
  match count, body with
  | 1, .call name (_input + 1) 0 => if total name then .unit else .hide 1 body
  | _, _ => .hide count body

theorem hideOutput_exact (M : Interp) (ρ : Name → PRel) (total : Name → Bool)
    (htotal : ∀ name, total name = true → IsTotal (ρ name))
    (count : Nat) (body : Graph) (σ : Assignment) :
    (hideOutput total count body).holds M ρ σ ↔ (.hide count body : Graph).holds M ρ σ := by
  fun_cases hideOutput total count body
  case case1 name input h =>
    change True ↔ ∃ χ : Fin 1 → GTerm, (σ.enter χ (input + 1), σ.enter χ 0) ∈ ρ name
    constructor
    · intro _
      obtain ⟨value, hv⟩ := htotal name h (σ input)
      let χ : Fin 1 → GTerm := fun _ => value
      refine ⟨χ, ?_⟩
      rw [Assignment.enter_outer]
      change (σ input, σ.enter χ (⟨0, by decide⟩ : Fin 1).val) ∈ ρ name
      rw [Assignment.enter_local]
      exact hv
    · intro _
      trivial
  all_goals rfl

def compile (functional total : Name → Bool) : Graph → Graph
  | .both a b => fuse functional (compile functional total a) (compile functional total b)
  | .choice a b => .choice (compile functional total a) (compile functional total b)
  | .hide count body => hideOutput total count (compile functional total body)
  | atom => atom

theorem compile_exact (M : Interp) (ρ : Name → PRel) (functional total : Name → Bool)
    (hf : ∀ name, functional name = true → IsFunctional (ρ name))
    (ht : ∀ name, total name = true → IsTotal (ρ name))
    (graph : Graph) (σ : Assignment) :
    (compile functional total graph).holds M ρ σ ↔ graph.holds M ρ σ := by
  induction graph generalizing σ with
  | both a b iha ihb =>
    exact (fuse_exact M ρ functional hf _ _ σ).trans (and_congr (iha σ) (ihb σ))
  | choice a b iha ihb => exact or_congr (iha σ) (ihb σ)
  | hide count body ih =>
    exact (hideOutput_exact M ρ total ht _ _ σ).trans (exists_congr (fun χ => ih (σ.enter χ)))
  | _ => rfl

def compileProgramQuery (P : Program) (query : Graph) : Graph := compile (infer P) (inferTotal P) query

theorem compileProgramQuery_exact (P : Program) (query : Graph) :
    (compileProgramQuery P query).pairsAt P.sorts.interp (P.meaningAt P.sorts.interp) =
      query.pairsAt P.sorts.interp (P.meaningAt P.sorts.interp) := by
  ext pair
  unfold Graph.pairsAt
  exact exists_congr (fun σ => and_congr_right (fun _ => and_congr_right (fun _ =>
    compile_exact _ _ _ _ (infer_sound P) (inferTotal_sound P) query σ)))

theorem compileProgramQuery_lowered (P : Program) (query : Graph) :
    (compileProgramGraph P).pairs (compileProgramQuery P query) =
      (compileProgramGraph P).pairs query := by
  change (compileProgramQuery P query).pairsAt P.sorts.interp
    ((compileProgramGraph P).meaningAt P.sorts.interp) =
    query.pairsAt P.sorts.interp ((compileProgramGraph P).meaningAt P.sorts.interp)
  rw [compileProgramGraph_meaningAt]
  exact compileProgramQuery_exact P query

private def testProgram : Program := ⟨[
    ("total", RelOf.rw (.var 3) (.app (.sym "s") (.var 3))),
    ("partial", RelOf.rw (.sym "z") (.sym "u")),
    ("nonfunctional", RelOf.rw (.var 1) (.var 2))
  ], []⟩

#guard compileProgramQuery testProgram (.both (.call "total" 0 1) (.call "total" 0 2)) ==
  .both (.call "total" 0 1) (.equation (.var 1) (.var 2))
#guard compileProgramQuery testProgram (.hide 1 (.call "total" 1 0)) == .unit
#guard compileProgramQuery testProgram (.hide 1 (.call "partial" 1 0)) == .hide 1 (.call "partial" 1 0)
#guard compileProgramQuery testProgram (.both (.call "nonfunctional" 0 1) (.call "nonfunctional" 0 2)) ==
  .both (.call "nonfunctional" 0 1) (.call "nonfunctional" 0 2)

end RwLog.Optimized.Functional
