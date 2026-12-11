import RwLogVerified.RuntimeCompletion
import RwLog.Runtime.ScopedEngineCorrect

/-! The live component walk uses stamped table slots and a private stack.
Each successful pulse reads one dependency record on the shared agenda. -/

namespace RwLogVerified.RuntimeComponent

open Aeneas Aeneas.Std Result rwlog_agenda
open alloc.vec (Vec)
open completion (ComponentError ComponentProbe ProbeResult)

abbrev Dependencies := Option Usize × Option Usize

structure GraphAt {G : Type} (native : completion.ComponentGraph G) (marks : G → Usize → U64)
    (observed : G → Usize → Option Dependencies) : Prop where
  read : ∀ graph node, native.quiet_dependencies graph node ⦃ outcome =>
    ∀ ready, outcome = .Ok ready → ready = observed graph node ⦄
  stamp : ∀ graph node token, native.stamp graph node token ⦃ out =>
    ∀ fresh, out.1 = .Ok fresh →
      (fresh = true ↔ marks graph node ≠ token) ∧
        ∀ target, marks out.2 target = if target = node then token else marks graph target ⦄
  reserve : ∀ before, native.reserve before ⦃ out => out.2 = before ⦄
  pop : ∀ before, native.pop before ⦃ (node, tail) =>
    match node with
    | none => before.val = [] ∧ tail.val = []
    | some top => before.val = tail.val ++ [top] ⦄

theorem input_ready_spec (closed : Bool) (work cursor rows : Usize) :
    completion.component_input_ready closed work cursor rows ⦃ ready =>
      ready = true ↔ cursor = rows ∧ (closed = true ∨ work = 0#usize) ⦄ := by
  unfold completion.component_input_ready
  cases closed <;> split <;> simp_all [WP.spec_ok]

theorem note_row_work_spec (probe : ComponentProbe) (marked : U64) :
    completion.note_row_work probe marked ⦃ after =>
      after = { probe with dirty := (probe.dirty || decide (marked = probe.stamp)) } ⦄ := by
  unfold completion.note_row_work
  split <;> simp_all [WP.spec_ok]

theorem begin_component_spec {G : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (graph : G) (root : Usize) (token : U64) :
    completion.begin_component native graph root token ⦃ (outcome, next) =>
      ∀ probe, outcome = .Ok probe →
        probe.root = root ∧ probe.stamp = token ∧ probe.next.val = [root] ∧ probe.dirty = false ∧
        ∀ target, marks next target = if target = root then token else marks graph target ⦄ := by
  unfold completion.begin_component
  refine WP.spec_bind (law.reserve (Vec.new Usize)) ?_
  rintro ⟨reserved, next⟩ eq
  change next = Vec.new Usize at eq
  subst next
  change (if reserved = true then _ else _) ⦃ _ => _ ⦄
  split
  · refine WP.spec_bind (law.stamp graph root token) ?_
    rintro ⟨marked, updated⟩ changes
    cases marked with
    | Err => simp [WP.spec_ok]
    | Ok fresh =>
      have receipt := changes fresh rfl
      cases fresh with
      | false => simp [WP.spec_ok]
      | true =>
        have room : (Vec.new Usize).val.length < Usize.max := by
          change 0 < Usize.max
          scalar_tac
        refine WP.spec_bind (Vec.push_spec (Vec.new Usize) root room) ?_
        intro stack added
        apply (WP.spec_ok _).mpr
        intro probe returned
        cases returned
        exact ⟨rfl, rfl, by simpa [Vec.new] using added, rfl, receipt.2⟩
  · simp [WP.spec_ok]

private def added (marks : Usize → U64) (token : U64) (dependency : Option Usize) : List Usize :=
  dependency.toList.filter fun node => decide (marks node ≠ token)

private structure DiscoveryAt {G : Type} (marks : G → Usize → U64)
    (beforeGraph afterGraph : G) (before after : ComponentProbe) (dependency : Option Usize) : Prop where
  sameRoot : after.root = before.root
  sameStamp : after.stamp = before.stamp
  sameFlag : after.dirty = before.dirty
  next : after.next.val = before.next.val ++ added (marks beforeGraph) before.stamp dependency
  marked : ∀ target, marks afterGraph target = if dependency = some target then before.stamp else marks beforeGraph target

private theorem discover_spec {G : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (graph : G) (probe : ComponentProbe) (dependency : Option Usize) :
    completion.discover native graph probe dependency ⦃ (outcome, updated, after) =>
      outcome = .Ok () → DiscoveryAt marks graph updated probe after dependency ⦄ := by
  unfold completion.discover
  cases dependency with
  | none =>
    apply (WP.spec_ok _).mpr
    intro _
    exact ⟨rfl, rfl, rfl, by simp [added], by simp⟩
  | some source =>
    refine WP.spec_bind (law.stamp graph source probe.stamp) ?_
    rintro ⟨marked, updated⟩ receipt
    cases marked with
    | Err => simp [WP.spec_ok]
    | Ok fresh =>
      have changes := receipt fresh rfl
      cases fresh with
      | false =>
        have seen : marks graph source = probe.stamp := by
          by_contra missing
          exact Bool.noConfusion (changes.1.mpr missing)
        exact (WP.spec_ok _).mpr fun _ =>
          ⟨rfl, rfl, rfl, by simp [added, seen], fun target => by simpa [eq_comm] using changes.2 target⟩
      | true =>
        have notSeen := changes.1.mp rfl
        change (if probe.next.len = core.num.Usize.MAX then _ else _) ⦃ _ => _ ⦄
        split
        · simp [WP.spec_ok]
        · rename_i hasRoom
          refine WP.spec_bind (law.reserve probe.next) ?_
          rintro ⟨reserved, pending⟩ unchanged
          change pending = probe.next at unchanged
          subst pending
          change (if reserved = true then _ else _) ⦃ _ => _ ⦄
          split
          · have room : probe.next.val.length < Usize.max := by
              have different : probe.next.len.val ≠ core.num.Usize.MAX.val :=
                fun same => hasRoom (UScalar.val_eq_imp _ _ same)
              scalar_tac
            step with Vec.push_spec probe.next source room as ⟨pending, pushed⟩
            intro _
            have freshWord : (marks graph source).val ≠ probe.stamp.val :=
              fun same => notSeen (UScalar.val_eq_imp _ _ same)
            refine ⟨rfl, rfl, rfl, ?_, fun target => by simpa [eq_comm] using changes.2 target⟩
            simpa [added, freshWord] using pushed
          · simp [WP.spec_ok]

structure Visited {G : Type} (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (beforeGraph afterGraph : G) (before after : ComponentProbe) : Prop where
  clean : before.dirty = false
  sameRoot : after.root = before.root
  sameStamp : after.stamp = before.stamp
  nextClean : after.dirty = false
  read : ∃ (node : Usize) (tail : List Usize) (left right : Option Usize) (between : G),
    before.next.val = tail ++ [node] ∧ observed beforeGraph node = some (left, right) ∧
      after.next.val = tail ++ added (marks beforeGraph) before.stamp left ++ added (marks between) before.stamp right ∧
      ∀ target,
        marks between target = (if left = some target then before.stamp else marks beforeGraph target) ∧
        marks afterGraph target = (if right = some target then before.stamp else marks between target)

private def ServiceAt {G : Type} (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (graph : G) (probe : ComponentProbe)
    (out : core.result.Result ProbeResult ComponentError × G × ComponentProbe) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok (.Retry root) => probe.dirty = true ∧ root = probe.root ∧ out.2.1 = graph ∧ out.2.2 = probe
  | .Ok (.Busy root) => root = probe.root ∧
      ∃ node, probe.next.val = out.2.2.next.val ++ [node] ∧ observed graph node = none
  | .Ok .Pending => Visited marks observed graph out.2.1 probe out.2.2 ∧ out.2.2.next.val ≠ []
  | .Ok (.Sealed root) => Visited marks observed graph out.2.1 probe out.2.2 ∧
      root = probe.root ∧ out.2.2.next.val = []

/-- The actual walk either services the top stamped table and records its
two edges, declines a busy dependency, or retries after a watched mutation.
A successful seal has exhausted its entire stack. -/
theorem service_component_spec {G : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (graph : G) (probe : ComponentProbe) :
    completion.service_component native graph probe ⦃ out => ServiceAt marks observed graph probe out ⦄ := by
  unfold completion.service_component
  split
  · rename_i dirty
    exact (WP.spec_ok _).mpr ⟨dirty, rfl, rfl, rfl⟩
  · rename_i clean
    have cleanFlag : probe.dirty = false := Bool.eq_false_of_not_eq_true clean
    refine WP.spec_bind (law.pop probe.next) ?_
    rintro ⟨top, tail⟩ stacked
    cases top with
    | none => exact (WP.spec_ok _).mpr trivial
    | some node =>
      refine WP.spec_bind (law.read graph node) ?_
      intro nextDeps read
      cases nextDeps with
      | Err => exact (WP.spec_ok _).mpr trivial
      | Ok deps =>
        have dependency := read deps rfl
        cases deps with
        | none => exact (WP.spec_ok _).mpr ⟨rfl, node, stacked, dependency.symm⟩
        | some pair =>
          obtain ⟨left, right⟩ := pair
          refine WP.spec_bind (discover_spec native marks observed law graph { probe with next := tail } left) ?_
          rintro ⟨addedLeft, between, staged⟩ discoverLeft
          cases addedLeft with
          | Err => exact (WP.spec_ok _).mpr trivial
          | Ok accepted =>
            cases accepted
            have first := discoverLeft rfl
            refine WP.spec_bind (discover_spec native marks observed law between staged right) ?_
            rintro ⟨addedRight, updated, after⟩ discoverRight
            cases addedRight with
            | Err => exact (WP.spec_ok _).mpr trivial
            | Ok accepted =>
              cases accepted
              have second := discoverRight rfl
              have visited : Visited marks observed graph updated probe after := by
                refine ⟨cleanFlag, second.sameRoot.trans first.sameRoot, second.sameStamp.trans first.sameStamp,
                  second.sameFlag.trans (first.sameFlag.trans cleanFlag), node, tail.val, left, right,
                  between, stacked, dependency.symm, ?_, ?_⟩
                · simpa [first.next, first.sameStamp] using second.next
                · intro source
                  exact ⟨first.marked source, by simpa [first.sameStamp] using second.marked source⟩
              step with Vec.is_empty.spec after.next as ⟨empty, tested⟩
              cases empty with
              | true =>
                have done : after.next.val = [] := List.length_eq_zero_iff.mp (by
                  simpa [Vec.length] using tested.symm)
                exact (WP.spec_ok _).mpr ⟨visited, visited.sameRoot, done⟩
              | false =>
                have ready : after.next.val ≠ [] := by simpa [Vec.length] using tested.symm
                exact (WP.spec_ok _).mpr ⟨visited, ready⟩

private theorem mem_added (marks : Usize → U64) (token : U64) (dependency : Option Usize) (node : Usize) :
    node ∈ added marks token dependency ↔ dependency = some node ∧ marks node ≠ token := by
  simp only [added, List.mem_filter, Option.mem_toList, decide_eq_true_eq]

/-- A mark belongs either to a pending stack entry or to a checked node.
The evolving set of checked nodes is a proof view of the visits. -/
def Ledger {G : Type} (marks : G → Usize → U64) (graph : G) (probe : ComponentProbe)
    (checked : Set Usize) : Prop :=
  ∀ node, marks graph node = probe.stamp ↔ node ∈ probe.next.val ∨ node ∈ checked

theorem Visited.ledger {G : Type} {marks : G → Usize → U64} {observed : G → Usize → Option Dependencies}
    {graph updated : G} {before after : ComponentProbe} {checked : Set Usize}
    (visited : Visited marks observed graph updated before after)
    (previous : Ledger marks graph before checked) :
    ∃ node left right, observed graph node = some (left, right) ∧
      Ledger marks updated after (insert node checked) ∧
      ∀ target, left = some target ∨ right = some target → marks updated target = after.stamp := by
  obtain ⟨node, tail, left, right, between, beforeStack, read, afterStack, written⟩ := visited.read
  refine ⟨node, left, right, read, ?_, ?_⟩
  · intro target
    obtain ⟨first, second⟩ := written target
    have old := previous target
    rw [beforeStack, List.mem_append, List.mem_singleton] at old
    rw [visited.sameStamp, second, afterStack]
    simp only [List.mem_append, mem_added, Set.mem_insert_iff]
    by_cases l : left = some target <;> by_cases r : right = some target <;>
      simp only [l, r, ite_true, ite_false] at first ⊢ <;>
      simp only [first] <;> tauto
  · intro target incoming
    obtain ⟨first, second⟩ := written target
    rw [visited.sameStamp, second, first]
    rcases incoming with leftEdge | rightEdge
    · simp [leftEdge]
    · simp [rightEdge]

/-- The queue's actual work notification invalidates a walk that has
queued or visited the affected table. -/
theorem watched_work_invalidates {G : Type} {marks : G → Usize → U64} {graph : G}
    {probe : ComponentProbe} {checked : Set Usize} (known : Ledger marks graph probe checked)
    (node : Usize) :
    completion.note_row_work probe (marks graph node) ⦃ after =>
      Ledger marks graph after checked ∧
        (node ∈ probe.next.val ∨ node ∈ checked → after.dirty = true) ⦄ := by
  apply WP.spec_mono (note_row_work_spec probe (marks graph node))
  intro after eq
  subst after
  refine ⟨known, fun found => ?_⟩
  have marked := (known node).mpr found
  simp [marked]

end RwLogVerified.RuntimeComponent
