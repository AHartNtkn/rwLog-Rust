import RwLog.Optimized.Closure

/-!
# Reuse across immutable program revisions

Discover the names reachable from a query and compare their actual
definition bodies across revisions. Sort declarations are compared in
order, including any declarations that might give a previously empty sort
meaning. A successful check preserves the entire query relation.
-/

namespace RwLog.Optimized.Dependency

def direct (P : Program) (name : Name) : Finset Name := (P.body name).calls.toFinset

def mentioned (P : Program) (q : Rel) : List Name :=
  q.calls ++ P.defs.flatMap (fun entry => entry.2.calls)

def carrier (P : Program) (q : Rel) : Finset Name := (mentioned P q).toFinset

private theorem body_eq_zero_or_mem (P : Program) (name : Name) :
    P.body name = .zero ∨ (name, P.body name) ∈ P.defs := by
  unfold ProgramOf.body
  cases h : P.defs.lookup name with
  | none => exact Or.inl rfl
  | some body =>
    right
    change (name, body) ∈ P.defs
    obtain ⟨before, after, hdefs, _⟩ := List.lookup_eq_some_iff.mp h
    rw [hdefs]
    exact List.mem_append_right _ List.mem_cons_self

theorem direct_subset_carrier (P : Program) (q : Rel) (n : Name) : direct P n ⊆ carrier P q := by
  intro dep hd
  rcases body_eq_zero_or_mem P n with he | he
  · simp [direct, he, RelOf.calls] at hd
  · have hm : dep ∈ (P.body n).calls := List.mem_toFinset.mp hd
    apply List.mem_toFinset.mpr
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(n, P.body n), he, hm⟩)

def discover (P : Program) (q : Rel) : Finset Name :=
  (Table.saturate (SemiNaive.unary (direct P)) q.calls.toFinset (carrier P q)).known

private theorem carrier_closed (P : Program) (q : Rel) :
    Table.Closed (SemiNaive.unary (direct P)) q.calls.toFinset (carrier P q) := by
  constructor
  · intro n hn
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hn))
  · intro dep hd
    obtain ⟨n, _, hn⟩ := Finset.mem_biUnion.mp hd
    exact direct_subset_carrier P q n hn

theorem discover_exact (P : Program) (q : Rel) (n : Name) :
    n ∈ discover P q ↔ SemiNaive.Reach (direct P) q.calls.toFinset n :=
  SemiNaive.unary_saturate_iff_reach (carrier_closed P q) n

theorem discover_query (P : Program) (q : Rel) : q.calls.toFinset ⊆ discover P q :=
  (Table.saturate_least (carrier_closed P q)).1.1

theorem discover_closed (P : Program) (q : Rel) {name : Name} (hn : name ∈ discover P q) :
    direct P name ⊆ discover P q := by
  intro dep hd
  exact (Table.saturate_least (carrier_closed P q)).1.2 (Finset.mem_biUnion.mpr ⟨name, hn, hd⟩)

/-- Transfer one inclusion through a closed set of unchanged definitions,
with both programs interpreted in the same constraint interpretation. -/
private theorem meaning_le {P Q : Program} (M : Interp) (relevant : Finset Name)
    (hclosed : ∀ n ∈ relevant, direct P n ⊆ relevant)
    (hbody : ∀ n ∈ relevant, P.body n = Q.body n) {n : Name} (hn : n ∈ relevant) :
    P.meaningAt M n ≤ Q.meaningAt M n := by
  let candidate : Name → PRel := fun m => if m ∈ relevant then Q.meaningAt M m else Set.univ
  have hc (m : Name) (hm : m ∈ relevant) : candidate m = Q.meaningAt M m := ite_eq_left hm
  have hfixed : P.stepAt M candidate ≤ candidate := by
    intro m
    by_cases hm : m ∈ relevant
    · change denoteAt M candidate (P.body m) ≤ candidate m
      rw [hc m hm, Closure.denoteAt_congr_calls M (P.body m) (fun dep hd =>
        hc dep (hclosed m hm (List.mem_toFinset.mpr hd))), hbody m hm, ← Q.meaningAt_eq M m]
    · change denoteAt M candidate (P.body m) ≤ candidate m
      rw [show candidate m = Set.univ from ite_eq_right hm]
      exact Set.subset_univ _
  have hle := OrderHom.lfp_le (P.stepAt M) hfixed n
  change P.meaningAt M n ≤ candidate n at hle
  rwa [hc n hn] at hle

theorem pairs_eq_of_agree {P Q : Program} {q : Rel}
    (hs : P.sorts = Q.sorts) (hb : ∀ n ∈ discover P q, P.body n = Q.body n) :
    P.pairs q = Q.pairs q := by
  let M := P.sorts.interp
  let relevant := discover P q
  have hQclosed (n : Name) (hn : n ∈ relevant) : direct Q n ⊆ relevant := by
    unfold direct
    rw [← hb n hn]
    exact discover_closed P q hn
  have hm (n : Name) (hn : n ∈ q.calls) : P.meaningAt M n = Q.meaningAt M n := by
    have h := discover_query P q (List.mem_toFinset.mpr hn)
    exact le_antisymm (meaning_le M relevant (fun n hn => discover_closed P q hn) hb h)
      (meaning_le M relevant hQclosed (fun n hn => (hb n hn).symm) h)
  unfold ProgramOf.pairs ProgramOf.semAt
  rw [← hs]
  exact Closure.denoteAt_congr_calls M q hm

/-- An executable structural certificate for this revision. A failed
certificate requests reevaluation; it makes no claim of inequivalence. -/
def checkReuse (P Q : Program) (q : Rel) : Bool :=
  let relevant := discover P q
  let names := (mentioned P q).filter (fun n => decide (n ∈ relevant))
  decide (P.sorts = Q.sorts) && names.all (fun n => decide (P.body n = Q.body n))

theorem checkReuse_eq_true_iff (P Q : Program) (q : Rel) :
    checkReuse P Q q = true ↔ P.sorts = Q.sorts ∧ ∀ n ∈ discover P q, P.body n = Q.body n := by
  simp only [checkReuse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter]
  have hsubset : discover P q ⊆ carrier P q :=
    (Table.saturate_least (carrier_closed P q)).2 (carrier_closed P q)
  constructor
  · rintro ⟨hs, hb⟩
    exact ⟨hs, fun n hn => hb n ⟨List.mem_toFinset.mp (hsubset hn), hn⟩⟩
  · rintro ⟨hs, hb⟩
    exact ⟨hs, fun n hn => hb n hn.2⟩

theorem checkReuse_sound {P Q : Program} {q : Rel} (h : checkReuse P Q q = true) :
    P.pairs q = Q.pairs q := by
  obtain ⟨hs, hb⟩ := (checkReuse_eq_true_iff P Q q).mp h
  exact pairs_eq_of_agree hs hb

private def snapshot (seed : Rel) : Program where
  defs := [
    ("p", .or (.call "seed") (.call "q")),
    ("q", .call "p"),
    ("seed", seed),
    ("independent", RelOf.at_ (.sym "u"))
  ]
  sorts := []

private def seeded := snapshot (RelOf.at_ (.sym "z"))
private def deleted := snapshot .zero

#guard checkReuse seeded deleted (.call "p") == false
#guard checkReuse deleted seeded (.call "q") == false
#guard checkReuse seeded deleted (.call "independent") == true
#guard checkReuse seeded { seeded with sorts := [("previously-undeclared", ⟨[], none⟩)] }
  (.call "p") == false

end RwLog.Optimized.Dependency
