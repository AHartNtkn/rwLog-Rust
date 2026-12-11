import RwLog.Optimized.DemandScc
import RwLog.Optimized.Productivity

/-! Source recognition for empty finite components of union and call rules. -/

namespace RwLog.Optimized.DemandSccSource

structure Row (size : Nat) where
  seeded : Bool
  calls : Finset (Fin size)

/-- Unsupported bodies conservatively carry a potential seed. -/
def scan (names : List Name) : Rel → Row names.length
  | .zero => ⟨false, ∅⟩
  | .call name => match names.finIdxOf? name with
    | some dependency => ⟨false, {dependency}⟩
    | none => ⟨true, ∅⟩
  | .or left right =>
    let a := scan names left
    let b := scan names right
    ⟨a.seeded || b.seeded, a.calls ∪ b.calls⟩
  | _ => ⟨true, ∅⟩

private theorem scan_false (names : List Name) (flags : Name → Bool) (query : Rel)
    (unseeded : (scan names query).seeded = false)
    (closed : ∀ i ∈ (scan names query).calls, flags (names.get i) = false) :
    Productivity.possible flags query = false := by
  induction query with
  | zero => rfl
  | span _ | and _ _ _ _ | seq _ _ _ _ | conv _ _ => simp [scan] at unseeded
  | call name =>
    cases found : names.finIdxOf? name with
    | none => simp [scan, found] at unseeded
    | some dependency =>
      have named := (List.finIdxOf?_eq_some_iff.mp found).1
      have hdep : dependency ∈ (scan names (.call name)).calls := by simp [scan, found]
      exact named ▸ closed dependency hdep
  | or left right hl hr =>
    have separated : (scan names left).seeded = false ∧ (scan names right).seeded = false := by
      simpa only [scan, Bool.or_eq_false_iff] using unseeded
    have leftClosed : ∀ i ∈ (scan names left).calls, flags (names.get i) = false :=
      fun i hi => closed i (Finset.mem_union_left _ hi)
    have rightClosed : ∀ i ∈ (scan names right).calls, flags (names.get i) = false :=
      fun i hi => closed i (Finset.mem_union_right _ hi)
    simp [Productivity.possible, hl separated.1 leftClosed, hr separated.2 rightClosed]

def rows (P : Program) (names : List Name) : Fin names.length → Row names.length :=
  fun i => scan names (P.body (names.get i))

def edges (P : Program) (names : List Name) : DemandScc.Edges names.length :=
  fun i => (rows P names i).calls

def seeds (P : Program) (names : List Name) : Finset (Fin names.length) :=
  Finset.univ.filter (fun i => (rows P names i).seeded)

def tryEmpty (P : Program) (names : List Name) (goal : Fin names.length) : Bool :=
  (DemandScc.compile (edges P names)).tryEmpty (seeds P names) ∅ goal

/-- An identified group can close together when each of its bodies is empty
under the group's false flags. The group may include separate zero exits. -/
theorem closedNames_exact {P : Program} {flags : Name → Bool}
    (checked : ∀ name, flags name = false → Productivity.possible flags (P.body name) = false)
    {name : Name} (inside : flags name = false) : P.pairs (.call name) = ∅ := by
  have upper : Productivity.Upper P flags := by
    intro n hbody
    cases hn : flags n with
    | true => rfl
    | false => exact (Bool.false_ne_true ((checked n hn).symm.trans hbody)).elim
  exact Productivity.empty_of_upper upper inside

theorem tryEmpty_component_exact {P : Program} {names : List Name} {goal : Fin names.length}
    (checked : tryEmpty P names goal = true)
    (member : Fin names.length)
    (inComponent : member ∈ DemandScc.component (DemandScc.reachRows (edges P names)) goal) :
    P.pairs (.call (names.get member)) = ∅ := by
  let group := DemandScc.component (DemandScc.reachRows (edges P names)) goal
  have inputs : ∀ i ∈ group, i ∉ seeds P names ∧ ∀ j ∈ edges P names i, j ∈ group := by
    have h := (DemandScc.closeEmpty_check (edges P names)
      (DemandScc.reachRows (edges P names)) (seeds P names) ∅ goal).mp checked
    simpa [group] using h
  let emptyNames := group.image names.get
  let flags : Name → Bool := fun name => decide (name ∉ emptyNames)
  apply closedNames_exact (P := P) (flags := flags)
  · intro name hflag
    have inside : name ∈ emptyNames := by simpa [flags] using hflag
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inside
    have localInput := inputs i hi
    have noSeed : (rows P names i).seeded = false := by
      simpa [seeds, Bool.not_eq_true] using localInput.1
    have depsClosed : ∀ j ∈ edges P names i, flags (names.get j) = false := by
      intro j hj
      exact decide_eq_false fun absent => absent (Finset.mem_image_of_mem names.get (localInput.2 j hj))
    exact scan_false names flags (P.body (names.get i)) noSeed depsClosed
  · exact decide_eq_false fun absent => absent (Finset.mem_image_of_mem names.get inComponent)

def tryEmptyName (P : Program) (names : List Name) (name : Name) : Bool :=
  match names.finIdxOf? name with
  | some goal => tryEmpty P names goal
  | none => false

theorem tryEmptyName_exact {P : Program} {names : List Name} {name : Name}
    (checked : tryEmptyName P names name = true) : P.pairs (.call name) = ∅ := by
  unfold tryEmptyName at checked
  split at checked
  · rename_i goal found
    exact (List.finIdxOf?_eq_some_iff.mp found).1 ▸
      tryEmpty_component_exact checked goal (DemandScc.component_contains_goal _ _)
  · contradiction

private def cycle : Program := ⟨[
  ("p", .or (.call "q") .zero),
  ("q", .call "p"),
  ("other", .span ⟨.sym "z", .sym "z", []⟩)
], []⟩

private def seededCycle : Program := ⟨[
  ("p", .or (.call "q") (.call "other")),
  ("q", .call "p"),
  ("other", .span ⟨.sym "z", .sym "z", []⟩)
], []⟩

#guard tryEmptyName cycle ["p", "q", "other"] "p"
#guard tryEmptyName cycle ["p", "q", "other"] "q"
#guard !(tryEmptyName cycle ["p", "q", "other"] "other")
#guard !(tryEmptyName cycle ["p"] "p")
#guard !(tryEmptyName seededCycle ["p", "q", "other"] "p")

theorem example_cycle_empty :
    cycle.pairs (.call "p") = ∅ ∧ cycle.pairs (.call "q") = ∅ :=
  ⟨tryEmptyName_exact (names := ["p", "q", "other"]) (by decide),
    tryEmptyName_exact (names := ["p", "q", "other"]) (by decide)⟩

end RwLog.Optimized.DemandSccSource
