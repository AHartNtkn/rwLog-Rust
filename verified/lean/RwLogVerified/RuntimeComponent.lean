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

def StampFrame {G Snapshot : Type} (native : completion.ComponentGraph G) (readout : G → Snapshot) : Prop :=
  ∀ graph node token, native.stamp graph node token ⦃ out => readout out.2 = readout graph ⦄

theorem begin_component_with_frame_spec {G Snapshot : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (readout : G → Snapshot) (frame : StampFrame native readout)
    (graph : G) (root : Usize) (token : U64) :
    completion.begin_component native graph root token ⦃ (outcome, next) =>
      readout next = readout graph ∧ (∀ probe, outcome = .Ok probe →
        probe.root = root ∧ probe.stamp = token ∧ probe.next.val = [root] ∧ probe.dirty = false ∧
        ∀ target, marks next target = if target = root then token else marks graph target) ⦄ := by
  unfold completion.begin_component
  refine WP.spec_bind (law.reserve (Vec.new Usize)) ?_
  rintro ⟨reserved, next⟩ eq
  change next = Vec.new Usize at eq
  subst next
  change (if reserved = true then _ else _) ⦃ _ => _ ⦄
  split
  · refine WP.spec_bind (WP.spec_and (law.stamp graph root token) (frame graph root token)) ?_
    rintro ⟨marked, updated⟩ ⟨changes, framed⟩
    cases marked with
    | Err => simp [WP.spec_ok, framed]
    | Ok fresh =>
      have receipt := changes fresh rfl
      cases fresh with
      | false => simp [WP.spec_ok, framed]
      | true =>
        have room : (Vec.new Usize).val.length < Usize.max := by
          change 0 < Usize.max
          scalar_tac
        refine WP.spec_bind (Vec.push_spec (Vec.new Usize) root room) ?_
        intro stack added
        apply (WP.spec_ok _).mpr
        refine ⟨framed, ?_⟩
        intro probe returned
        cases returned
        exact ⟨rfl, rfl, by simpa [Vec.new] using added, rfl, receipt.2⟩
  · simp [WP.spec_ok]

theorem begin_component_spec {G : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (graph : G) (root : Usize) (token : U64) :
    completion.begin_component native graph root token ⦃ (outcome, next) =>
      ∀ probe, outcome = .Ok probe →
        probe.root = root ∧ probe.stamp = token ∧ probe.next.val = [root] ∧ probe.dirty = false ∧
        ∀ target, marks next target = if target = root then token else marks graph target ⦄ :=
  WP.spec_mono (begin_component_with_frame_spec native marks observed law (fun _ => ()) (fun _ _ _ =>
    WP.spec_mono (law.stamp _ _ _) (fun _ _ => rfl)) graph root token) (fun _ result => result.2)

private def added (marks : Usize → U64) (token : U64) (dependency : Option Usize) : List Usize :=
  dependency.toList.filter fun node => decide (marks node ≠ token)

private structure DiscoveryAt {G : Type} (marks : G → Usize → U64)
    (beforeGraph afterGraph : G) (before after : ComponentProbe) (dependency : Option Usize) : Prop where
  sameRoot : after.root = before.root
  sameStamp : after.stamp = before.stamp
  sameFlag : after.dirty = before.dirty
  next : after.next.val = before.next.val ++ added (marks beforeGraph) before.stamp dependency
  marked : ∀ target, marks afterGraph target = if dependency = some target then before.stamp else marks beforeGraph target

private theorem discover_spec {G Snapshot : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (readout : G → Snapshot) (frame : StampFrame native readout)
    (graph : G) (probe : ComponentProbe) (dependency : Option Usize) :
    completion.discover native graph probe dependency ⦃ (outcome, updated, after) =>
      readout updated = readout graph ∧ (outcome = .Ok () → DiscoveryAt marks graph updated probe after dependency) ⦄ := by
  unfold completion.discover
  cases dependency with
  | none =>
    apply (WP.spec_ok _).mpr
    exact ⟨rfl, fun _ => ⟨rfl, rfl, rfl, by simp [added], by simp⟩⟩
  | some source =>
    refine WP.spec_bind (WP.spec_and (law.stamp graph source probe.stamp) (frame graph source probe.stamp)) ?_
    rintro ⟨marked, updated⟩ ⟨receipt, retained⟩
    cases marked with
    | Err => simp [WP.spec_ok, retained]
    | Ok fresh =>
      have changes := receipt fresh rfl
      cases fresh with
      | false =>
        have seen : marks graph source = probe.stamp := by
          by_contra missing
          exact Bool.noConfusion (changes.1.mpr missing)
        exact (WP.spec_ok _).mpr ⟨retained, fun _ =>
          ⟨rfl, rfl, rfl, by simp [added, seen], fun target => by simpa [eq_comm] using changes.2 target⟩⟩
      | true =>
        have notSeen := changes.1.mp rfl
        change (if probe.next.len = core.num.Usize.MAX then _ else _) ⦃ _ => _ ⦄
        split
        · simp [WP.spec_ok, retained]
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
            refine ⟨retained, ?_⟩
            intro _
            have freshWord : (marks graph source).val ≠ probe.stamp.val :=
              fun same => notSeen (UScalar.val_eq_imp _ _ same)
            refine ⟨rfl, rfl, rfl, ?_, fun target => by simpa [eq_comm] using changes.2 target⟩
            simpa [added, freshWord] using pushed
          · simp [WP.spec_ok, retained]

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
theorem service_component_with_frame_spec {G Snapshot : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (readout : G → Snapshot) (frame : StampFrame native readout)
    (graph : G) (probe : ComponentProbe) :
    completion.service_component native graph probe ⦃ out =>
      ServiceAt marks observed graph probe out ∧ readout out.2.1 = readout graph ⦄ := by
  unfold completion.service_component
  split
  · rename_i dirty
    exact (WP.spec_ok _).mpr ⟨⟨dirty, rfl, rfl, rfl⟩, rfl⟩
  · rename_i clean
    have cleanFlag : probe.dirty = false := Bool.eq_false_of_not_eq_true clean
    refine WP.spec_bind (law.pop probe.next) ?_
    rintro ⟨top, tail⟩ stacked
    cases top with
    | none => exact (WP.spec_ok _).mpr ⟨trivial, rfl⟩
    | some node =>
      refine WP.spec_bind (law.read graph node) ?_
      intro nextDeps read
      cases nextDeps with
      | Err => exact (WP.spec_ok _).mpr ⟨trivial, rfl⟩
      | Ok deps =>
        have dependency := read deps rfl
        cases deps with
        | none => exact (WP.spec_ok _).mpr ⟨⟨rfl, node, stacked, dependency.symm⟩, rfl⟩
        | some pair =>
          obtain ⟨left, right⟩ := pair
          refine WP.spec_bind (discover_spec native marks observed law readout frame graph { probe with next := tail } left) ?_
          rintro ⟨addedLeft, between, staged⟩ ⟨firstFrame, discoverLeft⟩
          cases addedLeft with
          | Err => exact (WP.spec_ok _).mpr ⟨trivial, firstFrame⟩
          | Ok accepted =>
            cases accepted
            have first := discoverLeft rfl
            refine WP.spec_bind (discover_spec native marks observed law readout frame between staged right) ?_
            rintro ⟨addedRight, updated, after⟩ ⟨secondFrame, discoverRight⟩
            cases addedRight with
            | Err => exact (WP.spec_ok _).mpr ⟨trivial, secondFrame.trans firstFrame⟩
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
                exact (WP.spec_ok _).mpr ⟨⟨visited, visited.sameRoot, done⟩, secondFrame.trans firstFrame⟩
              | false =>
                have ready : after.next.val ≠ [] := by simpa [Vec.length] using tested.symm
                exact (WP.spec_ok _).mpr ⟨⟨visited, ready⟩, secondFrame.trans firstFrame⟩

theorem service_component_spec {G : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (observed : G → Usize → Option Dependencies)
    (law : GraphAt native marks observed) (graph : G) (probe : ComponentProbe) :
    completion.service_component native graph probe ⦃ out => ServiceAt marks observed graph probe out ⦄ := by
  exact WP.spec_mono (service_component_with_frame_spec native marks observed law (fun _ => ())
    (fun _ _ _ => WP.spec_mono (law.stamp _ _ _) (fun _ _ => rfl)) graph probe) (fun _ effect => effect.1)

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

abbrev InputRegistration := completion.Input

/-- The non-stamp table fields observed by the live dependency reader. -/
structure TableSnapshot where
  closed : Usize → Bool
  rowWork : Usize → Usize
  rows : Usize → Usize
  probing : Usize → Bool
  inputs : Usize → Option InputRegistration × Option InputRegistration
  cursor : InputRegistration → Usize

def registered (tables : TableSnapshot) (node : Usize) : List InputRegistration :=
  (tables.inputs node).1.toList ++ (tables.inputs node).2.toList

def InputCurrent (tables : TableSnapshot) (input : InputRegistration) : Prop :=
  tables.cursor input = tables.rows input.source ∧
    (tables.closed input.source = true ∨ tables.rowWork input.source = 0#usize)

def openSource (tables : TableSnapshot) : Option InputRegistration → Option Usize
  | none => none
  | some input => if tables.closed input.source then none else some input.source

/-- The native reader skips closed tables. On an open table it checks the
local producer count and both registered reader frontiers. -/
def QuietReadAt (tables : TableSnapshot) (node : Usize) (edges : Dependencies) : Prop :=
  if tables.closed node then edges = (none, none) else
    tables.rowWork node = 0#usize ∧ tables.probing node = false ∧
      (∀ input ∈ registered tables node, InputCurrent tables input) ∧
      edges = (openSource tables (tables.inputs node).1, openSource tables (tables.inputs node).2)

def readerFrontier (tables : TableSnapshot) (input : InputRegistration) : completion.ReaderFrontier :=
  ⟨tables.closed input.source, tables.rowWork input.source, tables.cursor input, tables.rows input.source⟩

private theorem registered_drained {Error : Type} {tables : TableSnapshot}
    {read : InputRegistration → core.result.Result completion.ReaderFrontier Error}
    {input : Option InputRegistration} {progress : completion.InputProgress}
    (atInput : RuntimeCompletion.RegisteredInputAt read input (.Ok progress))
    (physical : ∀ registration ∈ input.toList, read registration = .Ok (readerFrontier tables registration))
    (bounded : ∀ registration ∈ input.toList,
      (tables.cursor registration).val ≤ (tables.rows registration.source).val)
    (drained : RuntimeCompletion.Drained progress) :
    ∀ registration ∈ input.toList, tables.closed registration.source = true ∧ InputCurrent tables registration := by
  intro registration member
  cases input with
  | none => simp at member
  | some selected =>
    have isSelected : registration = selected := (Option.some.inj (Option.mem_toList.mp member)).symm
    subst registration
    obtain ⟨frontier, exactRead, ready⟩ := atInput
    obtain rfl := core.result.Result.Ok.inj (exactRead.symm.trans (physical selected (by simp)))
    rcases drained with rfl | rfl
    · exact ⟨ready.1, UScalar.eq_of_val_eq ready.2.2, .inl ready.1⟩
    · have cursorEq : tables.cursor selected = tables.rows selected.source :=
        UScalar.eq_of_val_eq (by
          have h := bounded selected (by simp)
          have empty : (tables.rows selected.source).val = 0 := ready.2
          omega)
      exact ⟨ready.1, cursorEq, .inl ready.1⟩

private theorem registered_empty {Error : Type} {tables : TableSnapshot}
    {read : InputRegistration → core.result.Result completion.ReaderFrontier Error}
    {input : Option InputRegistration}
    (atInput : RuntimeCompletion.RegisteredInputAt read input (.Ok .Empty))
    (physical : ∀ registration ∈ input.toList, read registration = .Ok (readerFrontier tables registration)) :
    ∃ registration ∈ input.toList, tables.closed registration.source = true ∧ tables.rows registration.source = 0#usize := by
  cases input with
  | none => cases atInput
  | some selected =>
    obtain ⟨frontier, exactRead, empty⟩ := atInput
    obtain rfl := core.result.Result.Ok.inj (exactRead.symm.trans (physical selected (by simp)))
    exact ⟨selected, by simp, empty.1, UScalar.eq_of_val_eq
      (by simpa [readerFrontier] using empty.2)⟩

/-- A ready ordinary check either has every physical reader at its closed
frontier or has a physically empty closed input to a conjunction. -/
theorem registered_ready {Error : Type} {tables : TableSnapshot} {table : Usize}
    {read : InputRegistration → core.result.Result completion.ReaderFrontier Error}
    {join : Bool} {left right : completion.InputProgress}
    (observed : RuntimeCompletion.RegisteredProgressAt read join (tables.inputs table).1
      (tables.inputs table).2 (.Ok (join, left, right)))
    (physical : ∀ input ∈ registered tables table, read input = .Ok (readerFrontier tables input))
    (bounded : ∀ input ∈ registered tables table, (tables.cursor input).val ≤ (tables.rows input.source).val)
    (ready : RuntimeCompletion.Ready (tables.rowWork table).val join left right) :
    tables.rowWork table = 0#usize ∧
      ((∀ input ∈ registered tables table, tables.closed input.source = true ∧ InputCurrent tables input) ∨
        (join = true ∧ ∃ input ∈ registered tables table,
          tables.closed input.source = true ∧ tables.rows input.source = 0#usize)) := by
  obtain ⟨_, leftAt, rightAt⟩ := observed
  refine ⟨UScalar.eq_of_val_eq (by simpa using ready.1), ?_⟩
  have leftIn {input} (member : input ∈ (tables.inputs table).1.toList) :
      input ∈ registered tables table := List.mem_append_left _ member
  have rightIn {input} (member : input ∈ (tables.inputs table).2.toList) :
      input ∈ registered tables table := List.mem_append_right _ member
  rcases ready.2 with ⟨drainedLeft, drainedRight⟩ | ⟨joined, emptyLeft | emptyRight⟩
  · apply Or.inl
    intro input registeredInput
    rcases List.mem_append.mp registeredInput with first | second
    · exact registered_drained leftAt (fun _ member => physical _ (leftIn member))
        (fun _ member => bounded _ (leftIn member)) drainedLeft input first
    · exact registered_drained rightAt (fun _ member => physical _ (rightIn member))
        (fun _ member => bounded _ (rightIn member)) drainedRight input second
  · obtain ⟨input, member, closed, empty⟩ :=
      registered_empty (emptyLeft ▸ leftAt) (fun _ member => physical _ (leftIn member))
    exact .inr ⟨joined, input, leftIn member, closed, empty⟩
  · obtain ⟨input, member, closed, empty⟩ :=
      registered_empty (emptyRight ▸ rightAt) (fun _ member => physical _ (rightIn member))
    exact .inr ⟨joined, input, rightIn member, closed, empty⟩

private theorem quiet_input_decodes {Error : Type} {tables : TableSnapshot}
    {read : InputRegistration → core.result.Result completion.ReaderFrontier Error}
    {input : Option InputRegistration} {source : Option Usize}
    (physical : ∀ registration ∈ input.toList, read registration = .Ok (readerFrontier tables registration))
    (checked : RuntimeCompletion.QuietInput read input source) :
    source = openSource tables input ∧ ∀ registration ∈ input.toList, InputCurrent tables registration := by
  cases input with
  | none => exact ⟨checked, by simp⟩
  | some registration =>
    obtain ⟨frontier, exactRead, ready, selected⟩ := checked
    obtain rfl := core.result.Result.Ok.inj (exactRead.symm.trans (physical registration (by simp)))
    refine ⟨selected, ?_⟩
    intro input present
    obtain rfl := Option.some.inj (Option.mem_toList.mp present)
    exact ready

/-- Instantiate the aggregate walk's read receipt using the extracted
input reader and the same physical table snapshot. -/
theorem quiet_read_spec {G Error : Type} (native : completion.ReaderFrontiers G Error)
    (graph : G) (tables : TableSnapshot) (node : Usize)
    (read : InputRegistration → core.result.Result completion.ReaderFrontier Error)
    (frontiers : ∀ input, native.reader_frontier graph input ⦃ out => out = read input ⦄)
    (registeredRead : ∀ input ∈ registered tables node, read input = .Ok (readerFrontier tables input)) :
    completion.component_dependencies native graph (tables.closed node) (tables.rowWork node)
      (tables.probing node) (tables.inputs node).1 (tables.inputs node).2 ⦃ outcome =>
        ∀ deps, outcome = .Ok (some deps) → QuietReadAt tables node deps ⦄ := by
  apply WP.spec_mono (RuntimeCompletion.component_dependencies_spec native graph read frontiers (tables.closed node)
    (tables.rowWork node) (tables.probing node) (tables.inputs node).1 (tables.inputs node).2)
  intro outcome observed deps returned
  have checked := observed deps.1 deps.2 returned
  cases closed : tables.closed node
  · simp only [closed, Bool.false_eq_true, ite_false] at checked
    simp only [QuietReadAt, closed, Bool.false_eq_true, ite_false]
    obtain ⟨idle, ordinary, left, right⟩ := checked
    obtain ⟨leftEdge, leftReaders⟩ := quiet_input_decodes
      (fun input present => registeredRead input (List.mem_append_left _ present)) left
    obtain ⟨rightEdge, rightReaders⟩ := quiet_input_decodes
      (fun input present => registeredRead input (List.mem_append_right _ present)) right
    refine ⟨idle, ordinary, ?_, Prod.ext leftEdge rightEdge⟩
    intro input present
    rcases List.mem_append.mp present with inLeft | inRight
    · exact leftReaders input inLeft
    · exact rightReaders input inRight
  · simp only [QuietReadAt, closed, ite_true]
    have exactEdges : deps.1 = none ∧ deps.2 = none := by simpa only [closed, ite_true] using checked
    exact Prod.ext exactEdges.1 exactEdges.2

/-- The table reads and mark writes use the same graph. A mark write
cannot change any reader frontier or row count. -/
structure QuietHost {G : Type} (native : completion.ComponentGraph G)
    (observed : G → Usize → Option Dependencies) (view : G → TableSnapshot) : Prop where
  read : ∀ graph node edges, observed graph node = some edges → QuietReadAt (view graph) node edges
  markFrame : StampFrame native view
  sealedIdle : ∀ graph node, (view graph).closed node = true → (view graph).rowWork node = 0#usize

def CheckedTable (tables : TableSnapshot) (marked : Usize → U64) (stamp : U64) (node : Usize) : Prop :=
  tables.closed node = false → tables.rowWork node = 0#usize ∧ tables.probing node = false ∧
    ∀ input ∈ registered tables node, InputCurrent tables input ∧
      (tables.closed input.source = false → marked input.source = stamp)

structure CheckedAt {G : Type} (marks : G → Usize → U64) (view : G → TableSnapshot)
    (graph : G) (probe : ComponentProbe) (checked : Set Usize) : Prop where
  ledger : Ledger marks graph probe checked
  root : marks graph probe.root = probe.stamp
  current : ∀ node ∈ checked, CheckedTable (view graph) (marks graph) probe.stamp node

/-- Effects of the host work between two calls on the same active walk.
The admitted set records successful producer admissions in this interval.
Dirty walks can still exist, but the next visit cannot succeed on one. -/
structure Interleave {G : Type} (marks : G → Usize → U64) (view : G → TableSnapshot)
    (before after : G) (probe next : ComponentProbe) (admitted : Set Usize) : Prop where
  root : next.root = probe.root
  stamp : next.stamp = probe.stamp
  stack : next.next.val = probe.next.val
  marksSame : ∀ node, marks after node = marks before node
  invalidated : ∀ node ∈ admitted, marks before node = probe.stamp → next.dirty = true
  sealed : ∀ node, (view before).closed node = true →
    (view after).closed node = true ∧ (view after).rows node = (view before).rows node
  idle : ∀ node, node ∉ admitted → (view before).rowWork node = 0#usize →
    (view after).rowWork node = 0#usize ∧ (view after).rows node = (view before).rows node
  layout : ∀ node, node ∉ admitted → (view before).rowWork node = 0#usize →
    (view after).inputs node = (view before).inputs node ∧ (view after).probing node = (view before).probing node
  cursor : ∀ node input, input ∈ registered (view before) node → input ∈ registered (view after) node →
    ((view before).cursor input).val ≤ ((view after).cursor input).val ∧
      ((view after).cursor input).val ≤ ((view after).rows input.source).val

private theorem Visited.keeps_mark {G : Type} {marks : G → Usize → U64}
    {observed : G → Usize → Option Dependencies} {graph updated : G} {before after : ComponentProbe}
    (visited : Visited marks observed graph updated before after) {node : Usize}
    (earlier : marks graph node = before.stamp) : marks updated node = after.stamp := by
  obtain ⟨_, _, _, _, _, _, _, _, writes⟩ := visited.read
  obtain ⟨left, right⟩ := writes node
  rw [visited.sameStamp, right, left, earlier]
  simp

private theorem read_dependencies {tables : TableSnapshot} {node : Usize}
    {deps : Dependencies} (read : QuietReadAt tables node deps) (live : tables.closed node = false)
    {input : InputRegistration} (found : input ∈ registered tables node)
    (openInput : tables.closed input.source = false) :
    deps.1 = some input.source ∨ deps.2 = some input.source := by
  simp only [QuietReadAt, live, Bool.false_eq_true, ite_false] at read
  rw [read.2.2.2]
  simp only [registered, List.mem_append, Option.mem_toList] at found
  rcases found with left | right
  · exact .inl (by simp [openSource, left, openInput])
  · exact .inr (by simp [openSource, right, openInput])

private theorem Visited.checked {G : Type} {native : completion.ComponentGraph G}
    {marks : G → Usize → U64} {observed : G → Usize → Option Dependencies} {view : G → TableSnapshot}
    {graph updated : G} {before after : ComponentProbe} {checked : Set Usize}
    (host : QuietHost native observed view) (visited : Visited marks observed graph updated before after)
    (framed : view updated = view graph) (recorded : CheckedAt marks view graph before checked) :
    ∃ node, CheckedAt marks view updated after (insert node checked) := by
  obtain ⟨node, left, right, read, ledger, marked⟩ := visited.ledger recorded.ledger
  refine ⟨node, ledger, ?_, ?_⟩
  · rw [visited.sameRoot]
    exact visited.keeps_mark recorded.root
  · intro target member
    rw [framed]
    intro live
    rcases Set.mem_insert_iff.mp member with rfl | prior
    · have fact := host.read graph target (left, right) read
      have openRead := fact
      simp only [QuietReadAt, live, Bool.false_eq_true, ite_false] at openRead
      refine ⟨openRead.1, openRead.2.1, fun input linked => ⟨openRead.2.2.1 input linked, ?_⟩⟩
      intro sourceOpen
      exact marked input.source (read_dependencies fact live linked sourceOpen)
    · obtain ⟨idle, notProbe, readers⟩ := recorded.current target prior live
      exact ⟨idle, notProbe, fun input linked => ⟨(readers input linked).1,
        fun sourceOpen => visited.keeps_mark ((readers input linked).2 sourceOpen)⟩⟩

private theorem Interleave.checked {G : Type} {marks : G → Usize → U64} {view : G → TableSnapshot}
    {before after : G} {probe next : ComponentProbe} {admitted checked : Set Usize}
    (frame : Interleave marks view before after probe next admitted)
    (clean : next.dirty = false) (recorded : CheckedAt marks view before probe checked) :
    CheckedAt marks view after next checked := by
  have quiet (node : Usize) (marked : marks before node = probe.stamp) : node ∉ admitted := by
    intro newWork
    have dirty := frame.invalidated node newWork marked
    rw [clean] at dirty
    cases dirty
  refine ⟨?_, ?_, ?_⟩
  · intro node
    rw [frame.marksSame, frame.stamp, frame.stack]
    exact recorded.ledger node
  · rw [frame.marksSame, frame.root, frame.stamp]
    exact recorded.root
  · intro node studied openAfter
    have openBefore : (view before).closed node = false := by
      cases was : (view before).closed node
      · rfl
      · exact (Bool.noConfusion (openAfter.symm.trans (frame.sealed node was).1))
    have notAdded := quiet node ((recorded.ledger node).mpr (.inr studied))
    obtain ⟨wasIdle, _, oldReaders⟩ := recorded.current node studied openBefore
    obtain ⟨sameInputs, sameMode⟩ := frame.layout node notAdded wasIdle
    refine ⟨(frame.idle node notAdded wasIdle).1, sameMode.trans (recorded.current node studied openBefore).2.1, ?_⟩
    intro input present
    have oldInput : input ∈ registered (view before) node := by
      simpa only [registered, sameInputs] using present
    obtain ⟨⟨oldCursor, sourceIdle⟩, sourceMarked⟩ := oldReaders input oldInput
    have ⟨stableRows, readySource⟩ : (view after).rows input.source = (view before).rows input.source ∧
        ((view after).closed input.source = true ∨ (view after).rowWork input.source = 0#usize) := by
      cases oldClosed : (view before).closed input.source
      · have idle : (view before).rowWork input.source = 0#usize :=
          sourceIdle.resolve_left (by simp [oldClosed])
        obtain ⟨work, sameRows⟩ := frame.idle input.source (quiet input.source (sourceMarked oldClosed)) idle
        exact ⟨sameRows, .inr work⟩
      · exact ⟨(frame.sealed input.source oldClosed).2, .inl (frame.sealed input.source oldClosed).1⟩
    obtain ⟨advances, bounded⟩ := frame.cursor node input oldInput present
    have cursorAt : (view after).cursor input = (view after).rows input.source := by
      apply UScalar.eq_of_val_eq
      rw [oldCursor, ← stableRows] at advances
      exact Nat.le_antisymm bounded advances
    refine ⟨⟨cursorAt, readySource⟩, ?_⟩
    intro sourceOpen
    have previouslyOpen : (view before).closed input.source = false := by
      cases oldClosed : (view before).closed input.source
      · rfl
      · exact (Bool.noConfusion (sourceOpen.symm.trans (frame.sealed input.source oldClosed).1))
    rw [frame.marksSame, frame.stamp]
    exact sourceMarked previouslyOpen

/-- The aggregate transcript contains only actual successful native
visits from the same walk. Busy, dirty, and capacity outcomes end the
attempt without a seal receipt. -/
inductive SuccessfulWalk {G : Type} (native : completion.ComponentGraph G)
    (marks : G → Usize → U64) (view : G → TableSnapshot) :
    G → ComponentProbe → Usize → G → ComponentProbe → Prop where
  | sealed {graph updated before after root} :
      completion.service_component native graph before = .ok (.Ok (.Sealed root), updated, after) →
      SuccessfulWalk native marks view graph before root updated after
  | visit {graph updated resume final before after next finished root admitted} :
      completion.service_component native graph before = .ok (.Ok .Pending, updated, after) →
      Interleave marks view updated resume after next admitted →
      SuccessfulWalk native marks view resume next root final finished →
      SuccessfulWalk native marks view graph before root final finished

private theorem SuccessfulWalk.clean {G : Type} {native : completion.ComponentGraph G}
    {marks : G → Usize → U64} {observed : G → Usize → Option Dependencies} {view : G → TableSnapshot}
    {graph final : G} {before after : ComponentProbe} {root : Usize}
    (law : GraphAt native marks observed) (run : SuccessfulWalk native marks view graph before root final after) :
    before.dirty = false := by
  have step := service_component_spec native marks observed law graph before
  cases run with
  | sealed ran => rw [ran, WP.spec_ok] at step; exact step.1.clean
  | visit ran _ _ => rw [ran, WP.spec_ok] at step; exact step.1.clean

private theorem SuccessfulWalk.checked {G : Type} {native : completion.ComponentGraph G}
    {marks : G → Usize → U64} {observed : G → Usize → Option Dependencies} {view : G → TableSnapshot}
    {graph final : G} {before after : ComponentProbe} {root : Usize}
    (law : GraphAt native marks observed) (host : QuietHost native observed view)
    (run : SuccessfulWalk native marks view graph before root final after)
    {prior : Set Usize} (recorded : CheckedAt marks view graph before prior) :
    ∃ checked, CheckedAt marks view final after checked ∧
      after.next.val = [] ∧ root = after.root ∧ root = before.root ∧ after.stamp = before.stamp := by
  induction run generalizing prior with
  | @sealed graph updated before after root ran =>
    have nativeStep := service_component_with_frame_spec native marks observed law view host.markFrame graph before
    rw [ran, WP.spec_ok] at nativeStep
    obtain ⟨⟨visited, reported, done⟩, framed⟩ := nativeStep
    obtain ⟨node, retained⟩ := visited.checked host framed recorded
    exact ⟨insert node prior, retained, done, reported.trans visited.sameRoot.symm, reported, visited.sameStamp⟩
  | @visit graph updated resume final before after next finished root admitted ran frame continues ih =>
    have nativeStep := service_component_with_frame_spec native marks observed law view host.markFrame graph before
    rw [ran, WP.spec_ok] at nativeStep
    obtain ⟨⟨visited, _⟩, framed⟩ := nativeStep
    obtain ⟨node, retained⟩ := visited.checked host framed recorded
    have resumed := frame.checked (continues.clean law) retained
    obtain ⟨done, current, empty, rootAt, rootBefore, stamp⟩ := ih resumed
    exact ⟨done, current, empty, rootAt, (rootBefore.trans frame.root).trans visited.sameRoot,
      (stamp.trans frame.stamp).trans visited.sameStamp⟩

/-- The checked members are exactly the tables marked by the fresh native
walk. Every open input of an open checked table belongs to those members. -/
structure ComponentSeal (tables : TableSnapshot) (marked : Usize → U64)
    (root : Usize) (stamp : U64) (checked : Set Usize) : Prop where
  membership : ∀ node, node ∈ checked ↔ marked node = stamp
  root : root ∈ checked
  idle : ∀ node ∈ checked, tables.rowWork node = 0#usize
  readers : ∀ node ∈ checked, tables.closed node = false → tables.probing node = false ∧
    ∀ input ∈ registered tables node, InputCurrent tables input ∧
      (tables.closed input.source = true ∨ input.source ∈ checked)

/-- A successful native walk consumes the original root and all of its
discovered open dependencies, with every retained open input up to date
at the final graph. No receipt is issued for a rejected walk. -/
theorem sealed_component_spec {G : Type} {native : completion.ComponentGraph G}
    {marks : G → Usize → U64} {observed : G → Usize → Option Dependencies} {view : G → TableSnapshot}
    (law : GraphAt native marks observed) (host : QuietHost native observed view)
    {initial graph final : G} {probe after : ComponentProbe} {root reported : Usize} {stamp : U64}
    (fresh : ∀ node, marks initial node ≠ stamp)
    (began : completion.begin_component native initial root stamp = .ok (.Ok probe, graph))
    (walk : SuccessfulWalk native marks view graph probe reported final after) :
    reported = root ∧ ∃ checked, ComponentSeal (view final) (marks final) root stamp checked := by
  have nativeBegin := begin_component_spec native marks observed law initial root stamp
  rw [began, WP.spec_ok] at nativeBegin
  obtain ⟨beganRoot, beganStamp, beganStack, _, beganMarks⟩ := nativeBegin probe rfl
  have initialChecked : CheckedAt marks view graph probe ∅ := by
    refine ⟨?_, ?_, by simp⟩
    · intro node
      rw [beganStamp, beganStack, beganMarks]
      by_cases atRoot : node = root
      · simp [atRoot]
      · simp [atRoot, fresh node]
    · simp [beganRoot, beganStamp, beganMarks]
  obtain ⟨checked, verified, empty, atRoot, rootBefore, stampAt⟩ := walk.checked law host initialChecked
  have rootEq := rootBefore.trans beganRoot
  have stampEq := stampAt.trans beganStamp
  have exactMarks (node : Usize) : node ∈ checked ↔ marks final node = stamp := by
    simpa only [empty, List.not_mem_nil, false_or, stampEq] using (verified.ledger node).symm
  refine ⟨rootEq, checked, exactMarks, (exactMarks root).mpr ?_, ?_, ?_⟩
  · rw [← rootEq, atRoot, ← stampEq]
    exact verified.root
  · intro node found
    cases live : (view final).closed node
    · exact (verified.current node found live).1
    · exact host.sealedIdle final node live
  · intro node found live
    obtain ⟨_, notProbe, current⟩ := verified.current node found live
    refine ⟨notProbe, fun input registered => ⟨(current input registered).1, ?_⟩⟩
    cases openInput : (view final).closed input.source
    · exact .inr ((exactMarks input.source).mpr (((current input registered).2 openInput).trans stampEq))
    · exact .inl rfl

private theorem SuccessfulWalk.final_visit {G : Type} {native : completion.ComponentGraph G}
    {marks : G → Usize → U64} {view : G → TableSnapshot}
    {graph stamped : G} {probe finished : ComponentProbe} {root : Usize}
    (walk : SuccessfulWalk native marks view graph probe root stamped finished) :
    ∃ last active, completion.service_component native last active = .ok (.Ok (.Sealed root), stamped, finished) := by
  induction walk with
  | @sealed last stamped active finished root ran => exact ⟨last, active, ran⟩
  | visit _ _ _ ih => exact ih

/-- Applying the successful transcript's last visit to the live scheduler
uses the checked frontiers when invoking its physical table seal. -/
theorem sealed_walk_dispatch {G Error : Type} {native : completion.ComponentGraph G}
    {marks : G → Usize → U64} {observed : G → Usize → Option Dependencies} {view : G → TableSnapshot}
    (law : GraphAt native marks observed) (host : QuietHost native observed view)
    {closure : completion.TableClosure G Error} {requests : completion.ComponentRequests G}
    (conversion : core.convert.From Error completion.ComponentError)
    {closureView : RuntimeCompletion.ClosureView G Error}
    {requestView : RuntimeCompletion.ComponentRequestView G} {valid : G → Prop}
    (closureLaw : RuntimeCompletion.ClosureLaws closure closureView valid)
    (requestLaw : RuntimeCompletion.ComponentRequestLaws requests requestView valid)
    (convert : completion.ComponentError → Error)
    (convertLaw : ∀ error, conversion.from error ⦃ out => out = convert error ⦄)
    {initial graph stamped : G} {probe finished : ComponentProbe} {root reported : Usize} {stamp : U64}
    (fresh : ∀ node, marks initial node ≠ stamp)
    (began : completion.begin_component native initial root stamp = .ok (.Ok probe, graph))
    (walk : SuccessfulWalk native marks view graph probe reported stamped finished)
    (validStamped : valid stamped)
    (releaseFrame : ∀ after, requestView.released stamped root after →
      view after = view stamped ∧ marks after = marks stamped) :
    ∃ last active,
      completion.service_component native last active = .ok (.Ok (.Sealed root), stamped, finished) ∧
      completion.advance_component native closure requests conversion last active ⦃ (result, after) =>
        valid after ∧ ∃ released checked, requestView.released stamped root released ∧
          ComponentSeal (view released) (marks released) root stamp checked ∧
          closureView.sealTable released root result after ⦄ := by
  obtain ⟨rfl, checked, sealed⟩ := sealed_component_spec law host fresh began walk
  obtain ⟨last, active, visited⟩ := walk.final_visit
  refine ⟨last, active, visited, ?_⟩
  apply WP.spec_mono (RuntimeCompletion.advance_component_spec native conversion closureLaw requestLaw
    convert convertLaw visited validStamped)
  rintro ⟨result, after⟩ ⟨validAfter, released, cleared, stood⟩
  obtain ⟨sameTables, sameMarks⟩ := releaseFrame released cleared
  refine ⟨validAfter, released, checked, cleared, ?_, stood⟩
  rwa [sameTables, sameMarks]

open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect in
/-- Give the component's registered producers their denotations. Active
members use local operator progress with the checked cursors. Previously
sealed inputs use their retained exact answers. -/
theorem ComponentSeal.root_exact
    {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64} {checked : Set Usize}
    (sealed : ComponentSeal tables marked root stamp checked)
    {plan : DecodedPlan} {M : Interp} {rows : Demand → Assignment → Prop}
    (demandOf : Usize → Demand)
    (saved : ∀ id, tables.closed id = true → Saved (plan := plan) (M := M) (demandOf id) (fun _ => rows))
    (localProgress : Progress plan M
      (fun demand => ∃ id ∈ checked, tables.closed id = false ∧ demandOf id = demand)
      (fun _ => rows)
      (fun demand => ∃ id, (id ∈ checked ∨ tables.closed id = true) ∧ demandOf id = demand))
    (sound : Supported plan M (fun _ => rows))
    (σ : Assignment) :
    rows (demandOf root) σ ↔ ∃ depth, Allowed plan M (demandOf root) depth σ := by
  apply component_exact localProgress ?_ sound ⟨root, .inl sealed.root, rfl⟩ σ
  rintro demand ⟨id, member, rfl⟩
  cases live : tables.closed id with
  | true => exact .inr (saved id live)
  | false =>
    have active : id ∈ checked := member.resolve_right (by simp [live])
    exact .inl ⟨id, active, live, rfl⟩

open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect in
/-- Once the native component seal supplies the exact root observation,
the public lifecycle check reports that observation with the same pairs
as the pinned evaluator. -/
theorem ComponentSeal.completed_report_matches_reference
    {tables : TableSnapshot} {marked : Usize → U64} {root : Usize} {stamp : U64} {checked : Set Usize}
    (sealed : ComponentSeal tables marked root stamp checked)
    {plan : DecodedPlan} {P : Program} {query : Rel} {rows : Demand → Assignment → Prop}
    (compiled : plan.SourceAt P query) (wellFormed : P.WellFormed query)
    (demandOf : Usize → Demand) (address : demandOf root = ⟨plan.root, []⟩)
    (saved : ∀ id, tables.closed id = true →
      Saved (plan := plan) (M := plan.sorts.interp) (demandOf id) (fun _ => rows))
    (localProgress : Progress plan plan.sorts.interp
      (fun demand => ∃ id ∈ checked, tables.closed id = false ∧ demandOf id = demand)
      (fun _ => rows)
      (fun demand => ∃ id, (id ∈ checked ∨ tables.closed id = true) ∧ demandOf id = demand))
    (sound : Supported plan plan.sorts.interp (fun _ => rows))
    (queued : Bool) (count : Outstanding) (failed : Bool) (first next : U64) (closedRoot : Bool) :
    completion.query_lifecycle queued count failed first next closedRoot ⦃ status =>
      status = .Complete → rootReport plan (fun _ => rows) 0 = EpochTrace.runtime.allEmittedPairs P query ⦄ := by
  have settled : Saved (plan := plan) (M := plan.sorts.interp) ⟨plan.root, []⟩ (fun _ => rows) := by
    refine ⟨0, fun depth σ allowed => ?_⟩
    rw [← address] at allowed ⊢
    exact (sealed.root_exact demandOf saved localProgress sound σ).mpr ⟨depth, allowed⟩
  refine WP.spec_mono (RuntimeCompletion.query_completion_exact compiled rows sound
    queued count failed first next closedRoot (fun _ => settled)) ?_
  intro status correct complete
  exact (correct complete).trans (EpochTrace.allEmittedPairs_eq_pairs wellFormed).symm

end RwLogVerified.RuntimeComponent
