import RwLogVerified.RelationalRestriction

/-! The executable separator cursor scans one incident domain and retains exactly
the values that extend all incident factors. -/
namespace RwLogVerified.RelationalFiber

open Aeneas Aeneas.Std Result rwlog_relational
open RelationalRestriction (PrefixAt restrict_terminates)

private theorem resultWitness {α : Type} {run : Result α} {property : α → Prop}
    (verified : run ⦃ value => property value ⦄) : ∃ value, run = .ok value ∧ property value := by
  cases returned : run with
  | ret value => exact ⟨value, rfl, by simpa only [returned, WP.spec_ok] using verified⟩
  | vis effect next => simp only [returned, WP.spec_vis] at verified
  | div => simp only [returned, WP.spec_div] at verified

private theorem deref_val {α : Type} (vector : alloc.vec.Vec α) : vector.deref.val = vector.val := by
  simp only [alloc.vec.Vec.deref, Slice.from_val]

private theorem label_get (labels : alloc.vec.Vec Usize) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Usize) labels.deref i =
      .ok labels.val[i.val]? := by
  change ok labels.deref.val[i.val]? = _
  rw [deref_val]

def ChildrenAt (edges : Usize → Nat → Option Usize) (prefixes : List Usize)
    (value : Usize) (children : List Usize) : Prop :=
  List.Forall₂ (fun tip child => edges tip value.val = some child) prefixes children

def Supports (edges : Usize → Nat → Option Usize) (prefixes : List Usize) (value : Usize) : Prop :=
  ∀ tip ∈ prefixes, ∃ child, edges tip value.val = some child

def answers (fiber : join.Fiber) : List (Usize × List Usize) :=
  fiber.answers.val.map fun (value, children) => (value, children.val)

structure DriverAt (arena : trie.Trie) (edges : Usize → Nat → Option Usize)
    (prefixes : List Usize) (driver : Usize) (branch : trie.Branch) : Prop where
  stored : arena.nodes.val[driver.val]? = some branch
  incident : driver ∈ prefixes
  complete : ∀ value : Usize, value ∈ branch.labels.val ↔ ∃ child, edges driver value.val = some child

/-- The cached frontiers are exactly the successful restrictions of the scanned labels. -/
structure Ready (arena : trie.Trie) (edges : Usize → Nat → Option Usize)
    (branch : trie.Branch) (fiber : join.Fiber) : Prop where
  driver : DriverAt arena edges fiber.prefixes.val fiber.driver branch
  prefixes : ∀ tip ∈ fiber.prefixes.val, PrefixAt arena edges tip
  within : fiber.scanned.val ≤ branch.labels.val.length
  size : fiber.answers.val.length ≤ fiber.scanned.val
  exact : ∀ value children, (value, children) ∈ answers fiber ↔
    value ∈ branch.labels.val.take fiber.scanned.val ∧ ChildrenAt edges fiber.prefixes.val value children

theorem initial {arena edges branch fiber}
    (driver : DriverAt arena edges fiber.prefixes.val fiber.driver branch)
    (prefixes : ∀ tip ∈ fiber.prefixes.val, PrefixAt arena edges tip)
    (scan : fiber.scanned.val = 0) (empty : fiber.answers.val = []) : Ready arena edges branch fiber := by
  refine ⟨driver, prefixes, by simp [scan], by simp [empty], ?_⟩
  intro value children
  simp [answers, empty, scan]

private theorem children_unique {edges prefixes value first second}
    (left : ChildrenAt edges prefixes value first) (right : ChildrenAt edges prefixes value second) :
    first = second := by
  induction left generalizing second with
  | nil => cases right; rfl
  | cons edge _ tail =>
    cases right with
    | cons other rest =>
      rw [Option.some.inj (edge.symm.trans other), tail rest]

private theorem children_support {edges prefixes value children}
    (linked : ChildrenAt edges prefixes value children) : Supports edges prefixes value := by
  induction linked with
  | nil => simp [Supports]
  | @cons tip child _ _ edge _ tail =>
    intro atTip member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨child, edge⟩
    · exact tail atTip later

private theorem children_exists {edges prefixes value} (supported : Supports edges prefixes value) :
    ∃ children, ChildrenAt edges prefixes value children := by
  induction prefixes with
  | nil => exact ⟨[], .nil⟩
  | cons tip rest ih =>
    obtain ⟨child, edge⟩ := supported tip (by simp)
    obtain ⟨children, restAt⟩ := ih (fun atTip member => supported atTip (by simp [member]))
    exact ⟨child :: children, .cons edge restAt⟩

/-- Each successful probe consumes one driver label and either preserves the cache
or appends its exact ordered frontier. Exhaustion leaves the cursor unchanged. -/
theorem probe_exact {arena edges branch fiber} (ready : Ready arena edges branch fiber) :
    (fiber.scanned.val = branch.labels.val.length ∧ fiber.probe arena = .ok (false, fiber)) ∨
    (∃ after, fiber.probe arena = .ok (true, after) ∧ Ready arena edges branch after ∧
      after.prefixes = fiber.prefixes ∧ after.driver = fiber.driver ∧
      after.scanned.val = fiber.scanned.val + 1 ∧ fiber.answers.val <+: after.answers.val) := by
  have stored : arena.nodes.index_usize fiber.driver = .ok branch := by
    simp only [alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, ready.driver.stored]
  by_cases active : fiber.scanned.val < branch.labels.val.length
  · let value := branch.labels.val[fiber.scanned.val]
    have read : branch.labels.val[fiber.scanned.val]? = some value := List.getElem?_eq_getElem active
    have work : fiber.scanned.val + 1 ≤ Usize.max := by
      have bound := branch.labels.property
      omega
    obtain ⟨next, added, nextAt⟩ := resultWitness (Usize.add_spec
      (x := fiber.scanned) (y := 1#usize) (by simpa using work))
    have nextVal : next.val = fiber.scanned.val + 1 := nextAt
    have labels : branch.labels.val.take next.val = branch.labels.val.take fiber.scanned.val ++ [value] := by
      rw [nextVal, List.take_succ_eq_append_getElem active]
    have prefixes : ∀ tip ∈ fiber.prefixes.deref.val, PrefixAt arena edges tip := by
      simpa only [deref_val] using ready.prefixes
    obtain ⟨out, restricted, result⟩ := restrict_terminates prefixes value
    have execution : fiber.probe arena = (match out with
      | none => .ok (true, { fiber with scanned := next })
      | some children => do
        let extended ← alloc.vec.Vec.push fiber.answers (value, children)
        ok (true, { fiber with scanned := next, answers := extended })) := by
      cases out <;> simp only [join.Fiber.probe, alloc.vec.Vec.index_slice_index, stored, bind_ok,
        label_get, read, added, restricted]
    have within : next.val ≤ branch.labels.val.length := by omega
    right
    cases out with
    | none =>
      let after := { fiber with scanned := next }
      refine ⟨after, execution, ⟨ready.driver, ready.prefixes, within, ?_, ?_⟩,
        rfl, rfl, nextVal, ⟨[], List.append_nil _⟩⟩
      · change fiber.answers.val.length ≤ next.val
        exact ready.size.trans (by omega)
      · intro candidate row
        change (candidate, row) ∈ answers fiber ↔
          candidate ∈ branch.labels.val.take next.val ∧ ChildrenAt edges fiber.prefixes.val candidate row
        rw [ready.exact, labels, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨prior, linked⟩
          exact ⟨.inl prior, linked⟩
        · rintro ⟨prior | rfl, linked⟩
          · exact ⟨prior, linked⟩
          · obtain ⟨tip, member, absent⟩ := result
            obtain ⟨child, present⟩ := children_support linked tip (by simpa only [deref_val] using member)
            change edges tip value.val = none at absent
            rw [absent] at present
            contradiction
    | some children =>
      have linked : ChildrenAt edges fiber.prefixes.val value children.val := by
        simpa only [ChildrenAt, RelationalRestriction.Outcome, deref_val] using result
      have room : fiber.answers.val.length < Usize.max := by
        exact ready.size.trans_lt (active.trans_le branch.labels.property)
      obtain ⟨extended, pushed, extendedAt⟩ :=
        resultWitness (alloc.vec.Vec.push_spec fiber.answers (value, children) room)
      let after := { fiber with scanned := next, answers := extended }
      refine ⟨after, by simpa only [pushed, bind_ok] using execution,
        ⟨ready.driver, ready.prefixes, within, ?_, ?_⟩, rfl, rfl, nextVal, ?_⟩
      · change extended.val.length ≤ next.val
        rw [extendedAt, List.length_append]
        have known := ready.size
        simp only [List.length_singleton]
        omega
      · intro candidate row
        have cache : answers after = answers fiber ++ [(value, children.val)] := by
          change extended.val.map _ = _
          rw [extendedAt]
          simp [answers]
        rw [cache, List.mem_append, List.mem_singleton, ready.exact]
        change _ ↔ candidate ∈ branch.labels.val.take next.val ∧ ChildrenAt edges fiber.prefixes.val candidate row
        rw [labels, List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨prior, found⟩ | equal)
          · exact ⟨.inl prior, found⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
            exact ⟨.inr rfl, linked⟩
        · rintro ⟨prior | rfl, found⟩
          · exact .inl ⟨prior, found⟩
          · exact .inr (Prod.ext rfl (children_unique found linked))
      · change _ <+: extended.val
        rw [extendedAt]
        exact ⟨_, rfl⟩
  · have endAt := le_antisymm ready.within (Nat.le_of_not_gt active)
    left
    refine ⟨endAt, ?_⟩
    have missing := List.getElem?_eq_none (Nat.le_of_not_gt active)
    simp only [join.Fiber.probe, alloc.vec.Vec.index_slice_index, stored, bind_ok, label_get, missing]

/-- A trace counts productive probes, independently of whether the candidates match. -/
inductive Probes (arena : trie.Trie) : Nat → join.Fiber → join.Fiber → Prop where
  | zero (fiber) : Probes arena 0 fiber fiber
  | next {fuel before middle after} : before.probe arena = .ok (true, middle) →
      Probes arena fuel middle after → Probes arena (fuel + 1) before after

theorem complete_after_remaining {arena edges branch fiber} (ready : Ready arena edges branch fiber) :
    ∃ after, Probes arena (branch.labels.val.length - fiber.scanned.val) fiber after ∧
      Ready arena edges branch after ∧ after.prefixes = fiber.prefixes ∧ after.driver = fiber.driver ∧
      after.scanned.val = branch.labels.val.length ∧ after.probe arena = .ok (false, after) := by
  generalize bound : branch.labels.val.length - fiber.scanned.val = remaining
  induction remaining using Nat.strong_induction_on generalizing fiber with
  | h remaining ih =>
    rcases probe_exact ready with ⟨endAt, finished⟩ | ⟨next, ran, valid, prefixes, driver, moved, _⟩
    · have zero : remaining = 0 := by omega
      exact ⟨fiber, zero.symm ▸ .zero fiber, ready, rfl, rfl, endAt, finished⟩
    · have decrease : branch.labels.val.length - next.scanned.val < remaining := by
        have bounded := valid.within
        omega
      obtain ⟨after, ranRest, readyAfter, samePrefixes, sameDriver, complete, final⟩ :=
        ih _ decrease valid rfl
      have count : branch.labels.val.length - next.scanned.val + 1 = remaining := by
        have bounded := valid.within
        omega
      exact ⟨after, count ▸ .next ran ranRest, readyAfter, samePrefixes.trans prefixes,
        sameDriver.trans driver, complete, final⟩

theorem exhausted_intersection {arena edges branch fiber} (ready : Ready arena edges branch fiber)
    (exhausted : fiber.scanned.val = branch.labels.val.length) (value : Usize) :
    (∃ children, (value, children) ∈ answers fiber) ↔ Supports edges fiber.prefixes.val value := by
  constructor
  · rintro ⟨children, cached⟩
    exact children_support ((ready.exact value children).mp cached).2
  · intro supported
    obtain ⟨children, linked⟩ := children_exists supported
    have label := (ready.driver.complete value).mpr (supported fiber.driver ready.driver.incident)
    exact ⟨children, (ready.exact value children).mpr ⟨by simpa [exhausted] using label, linked⟩⟩

end RwLogVerified.RelationalFiber
