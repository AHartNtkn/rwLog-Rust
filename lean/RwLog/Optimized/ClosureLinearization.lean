import RwLog.Trusted.Semantics
import Mathlib.Logic.Relation

/-!
# Linearization of recursive composition

One definition may replace binary self-composition by extending a recursive
pair with a single seed edge. Its seed may itself refer to the definition or
to another mutually recursive definition. The proof compares the whole
least fixed point in a fixed interpretation.
-/

namespace RwLog.Optimized.ClosureLinearization

open Relation

def nonemptyClosure (seed : PRel) : PRel :=
  {p | TransGen (fun a b => (a, b) ∈ seed) p.1 p.2}

theorem seed_subset (seed : PRel) : seed ⊆ nonemptyClosure seed :=
  fun _ h => TransGen.single h

theorem closure_comp_subset (seed : PRel) :
    (nonemptyClosure seed).comp (nonemptyClosure seed) ⊆ nonemptyClosure seed :=
  fun _ ⟨_, left, right⟩ => TransGen.trans left right

private theorem closure_le_of_linear {seed target : PRel}
    (h : seed ∪ seed.comp target ⊆ target) : nonemptyClosure seed ⊆ target := by
  rintro ⟨start, finish⟩ (path : TransGen (fun a b => (a, b) ∈ seed) start finish)
  induction path using TransGen.head_induction_on with
  | single hedge => exact h (.inl hedge)
  | head hedge _ ih => exact h (.inr ⟨_, hedge, ih⟩)

def binaryBody (key : Name) (seed : Rel) : Rel :=
  .or seed (.seq (.call key) (.call key))

def linearBody (key : Name) (seed : Rel) : Rel :=
  .or seed (.seq seed (.call key))

/-- Replace the body at a declared name and retain the declaration order. -/
def replaceBody (P : Program) (key : Name) (body : Rel) : Program :=
  { P with defs := P.defs.map fun d => (d.1, if d.1 = key then body else d.2) }

@[simp] theorem replaceBody_sorts (P : Program) (key : Name) (body : Rel) :
    (replaceBody P key body).sorts = P.sorts := rfl

@[simp] theorem replaceBody_names (P : Program) (key : Name) (body : Rel) :
    (replaceBody P key body).defs.map Prod.fst = P.defs.map Prod.fst := by
  simp [replaceBody, List.map_map, Function.comp_def]

private theorem lookup_replace_other (entries : List (Name × Rel)) {key name : Name}
    (body : Rel) (hne : name ≠ key) :
    (entries.map fun d => (d.1, if d.1 = key then body else d.2)).lookup name =
      entries.lookup name := by
  induction entries with
  | nil => rfl
  | cons d entries ih =>
    by_cases he : name = d.1
    · subst name
      simp [List.lookup, hne]
    · have hb : (name == d.1) = false := Bool.eq_false_iff.mpr (fun h => he (beq_iff_eq.mp h))
      simp [List.lookup, hb, ih]

private theorem lookup_replace_key (entries : List (Name × Rel)) {key : Name}
    (body : Rel) (hk : key ∈ entries.map Prod.fst) :
    (entries.map fun d => (d.1, if d.1 = key then body else d.2)).lookup key =
      some body := by
  induction entries with
  | nil => simp at hk
  | cons d entries ih =>
    by_cases he : key = d.1
    · simp [he]
    · have hb : (key == d.1) = false := Bool.eq_false_iff.mpr (fun h => he (beq_iff_eq.mp h))
      have htail : key ∈ entries.map Prod.fst := by simpa [he] using hk
      simp [List.lookup, hb, ih htail]

theorem replaceBody_other (P : Program) {key name : Name} (body : Rel) (hne : name ≠ key) :
    (replaceBody P key body).body name = P.body name := by
  simp only [ProgramOf.body, replaceBody, lookup_replace_other P.defs body hne]

theorem replaceBody_key (P : Program) {key : Name} (body : Rel)
    (hk : key ∈ P.defs.map Prod.fst) : (replaceBody P key body).body key = body := by
  simp only [ProgramOf.body, replaceBody, lookup_replace_key P.defs body hk, Option.getD_some]

variable {original compiled : Program} {key : Name} {seed : Rel}

theorem linear_meaning (M : Interp)
    (hbody : compiled.body key = linearBody key seed) :
    compiled.meaningAt M key = nonemptyClosure (denoteAt M (compiled.meaningAt M) seed) := by
  classical
  let meaning := compiled.meaningAt M
  let base := denoteAt M meaning seed
  have hstep : base ∪ base.comp (meaning key) = meaning key := by
    have h := compiled.meaningAt_eq M key
    rw [hbody] at h
    exact h.symm
  let closed := nonemptyClosure base
  have hbelow : closed ⊆ meaning key :=
    closure_le_of_linear (by rw [hstep])
  let candidate := Function.update meaning key closed
  have hcand : candidate ≤ meaning := by
    intro name
    by_cases he : name = key
    · subst name
      simpa only [candidate, Function.update_self] using hbelow
    · simp [candidate, Function.update_of_ne he]
  have hprefixed : compiled.stepAt M candidate ≤ candidate := by
    intro name p h
    change p ∈ denoteAt M candidate (compiled.body name) at h
    by_cases he : name = key
    · subst name
      rw [hbody] at h
      change p ∈ denoteAt M candidate seed ∪
        (denoteAt M candidate seed).comp (candidate key) at h
      have hkey : candidate key = closed := Function.update_self _ _ _
      rw [hkey] at h ⊢
      rcases h with hseed | ⟨middle, hfirst, hrest⟩
      · exact seed_subset base (denoteAt_mono M hcand seed hseed)
      · exact closure_comp_subset base
          ⟨middle, seed_subset base (denoteAt_mono M hcand seed hfirst), hrest⟩
    · have hm := denoteAt_mono M hcand (compiled.body name) h
      rw [← compiled.meaningAt_eq M name] at hm
      simpa only [candidate, Function.update_of_ne he] using hm
  apply le_antisymm _ hbelow
  have hleast := OrderHom.lfp_le (compiled.stepAt M) hprefixed key
  change meaning key ⊆ candidate key at hleast
  change meaning key ⊆ closed
  simpa only [candidate, Function.update_self] using hleast

/-- The fixed point of the whole compiled program agrees at every name.
The seed need not be call-free or independent of the rewritten definition. -/
theorem meaning_eq (M : Interp)
    (hbefore : original.body key = binaryBody key seed)
    (hafter : compiled.body key = linearBody key seed)
    (hother : ∀ name ≠ key, compiled.body name = original.body name) :
    compiled.meaningAt M = original.meaningAt M := by
  apply le_antisymm
  · apply OrderHom.lfp_le (compiled.stepAt M)
    intro name p hp
    change p ∈ denoteAt M (original.meaningAt M) (compiled.body name) at hp
    by_cases he : name = key
    · subst name
      rw [hafter] at hp
      have hsource := original.meaningAt_eq M key
      rw [hbefore] at hsource
      change original.meaningAt M key = denoteAt M (original.meaningAt M) seed ∪
        (original.meaningAt M key).comp (original.meaningAt M key) at hsource
      rw [hsource]
      rcases hp with hseed | ⟨middle, hseed, hrest⟩
      · exact .inl hseed
      · refine .inr ⟨middle, ?_, hrest⟩
        rw [hsource]
        exact .inl hseed
    · rwa [hother name he, ← original.meaningAt_eq M name] at hp
  · apply OrderHom.lfp_le (original.stepAt M)
    intro name p hp
    change p ∈ denoteAt M (compiled.meaningAt M) (original.body name) at hp
    by_cases he : name = key
    · subst name
      rw [hbefore] at hp
      change p ∈ denoteAt M (compiled.meaningAt M) seed ∪
        (compiled.meaningAt M key).comp (compiled.meaningAt M key) at hp
      rw [linear_meaning M hafter] at hp ⊢
      exact hp.elim (fun h => seed_subset _ h) (fun h => closure_comp_subset _ h)
    · rwa [← hother name he, ← compiled.meaningAt_eq M name] at hp

theorem pairs_eq (hsorts : compiled.sorts = original.sorts)
    (hbefore : original.body key = binaryBody key seed)
    (hafter : compiled.body key = linearBody key seed)
    (hother : ∀ name ≠ key, compiled.body name = original.body name) (query : Rel) :
    compiled.pairs query = original.pairs query := by
  simp only [ProgramOf.pairs, ProgramOf.semAt, hsorts,
    meaning_eq original.sorts.interp hbefore hafter hother]

theorem replace_with_linear (P : Program) (key : Name) (seed query : Rel)
    (hk : key ∈ P.defs.map Prod.fst) (hbody : P.body key = binaryBody key seed) :
    (replaceBody P key (linearBody key seed)).pairs query = P.pairs query :=
  pairs_eq (original := P) (compiled := replaceBody P key (linearBody key seed))
    rfl hbody (replaceBody_key P _ hk)
    (fun _ => replaceBody_other P _) query

private theorem replaceBody_dependencies {Item : Type} (collect : Rel → List Item)
    (empty : collect .zero = []) (P : Program) (key : Name) (newBody : Rel)
    (covered : collect newBody ⊆ collect (P.body key)) :
    ((replaceBody P key newBody).defs.flatMap fun d => collect d.2) ⊆
      (P.defs.flatMap fun d => collect d.2) := by
  intro item hin
  obtain ⟨d, hd, hitem⟩ := List.mem_flatMap.mp hin
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hd
  by_cases he : old.1 = key
  · have hbody := covered (by simpa [he] using hitem)
    unfold ProgramOf.body at hbody
    cases hlookup : P.defs.lookup key with
    | none => simp [hlookup, empty] at hbody
    | some body =>
      obtain ⟨before, after, hdefs, _⟩ := List.lookup_eq_some_iff.mp hlookup
      refine List.mem_flatMap.mpr ⟨(key, body), ?_, ?_⟩
      · rw [hdefs]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · simpa [hlookup] using hbody
  · exact List.mem_flatMap.mpr ⟨old, hold, by simpa [he] using hitem⟩

/-- The rewrite preserves well-formedness and introduces no new
definitions, call names, spans, or sort declarations. -/
theorem replace_with_linear_wellFormed {P : Program} {q seed : Rel} {key : Name}
    (wf : P.WellFormed q) (hbody : P.body key = binaryBody key seed) :
    (replaceBody P key (linearBody key seed)).WellFormed q := by
  obtain ⟨hnames, hcalls, hsorts, hspans⟩ := wf
  refine ⟨by simpa only [replaceBody_names] using hnames, ?_, hsorts, ?_⟩
  · have hcovered : (linearBody key seed).calls ⊆ (P.body key).calls := by
      rw [hbody]
      intro name hn
      simpa [linearBody, binaryBody, RelOf.calls, or_assoc] using hn
    intro name hn
    rw [replaceBody_names]
    exact hcalls name (List.mem_append.mpr ((List.mem_append.mp hn).imp_right
      (fun h => replaceBody_dependencies RelOf.calls rfl P key _ hcovered h)))
  · have hcovered : (linearBody key seed).spans ⊆ (P.body key).spans := by
      rw [hbody]
      intro s hs
      simpa [linearBody, binaryBody, RelOf.spans] using hs
    intro s hs
    exact hspans s (List.mem_append.mpr ((List.mem_append.mp hs).imp_right
      (fun h => replaceBody_dependencies RelOf.spans rfl P key _ hcovered h)))

end RwLog.Optimized.ClosureLinearization
