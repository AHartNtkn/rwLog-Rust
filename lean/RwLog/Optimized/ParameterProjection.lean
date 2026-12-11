import RwLog.Optimized.Compiler

/-!
# Projecting untouched demand parameters

A caller binds a ground parameter and keeps it in the returned assignment.
The graph combines the subcomputation with every graph restriction of the
demand. The projected key retains the compiled program, the complete graph,
and every other ground binding. Cache entries denote complete answers for
their keys.
-/

namespace RwLog.Optimized.ParameterProjection

private def patOccurs (slot : Nat) : Pat → Bool
  | .var index => slot == index
  | .sym _ => false
  | .app left right => patOccurs slot left || patOccurs slot right

private theorem patOccurs_iff (slot : Nat) (pat : Pat) : patOccurs slot pat = true ↔ slot ∈ pat.vars := by
  induction pat with
  | var | sym => simp [patOccurs, Term.vars]
  | app _ _ left right => simp [patOccurs, Term.vars, left, right]

/-- Look for one outer slot. Each private prefix shifts its outer index.
An occurrence in either side of a choice or conjunction keeps the slot live. -/
def occurs (slot : Nat) : Graph → Bool
  | .empty | .unit => false
  | .equation left right => patOccurs slot left || patOccurs slot right
  | .domain predicate => patOccurs slot predicate
  | .call _ left right => slot == left || slot == right
  | .choice left right | .both left right => occurs slot left || occurs slot right
  | .hide count body => occurs (slot + count) body

theorem occurs_iff (slot : Nat) (graph : Graph) :
    occurs slot graph = true ↔ slot ∈ graph.freeSlots := by
  induction graph generalizing slot with
  | empty | unit => simp [occurs, Graph.freeSlots]
  | equation | domain => simp [occurs, Graph.freeSlots, patOccurs_iff]
  | call => simp [occurs, Graph.freeSlots]
  | choice _ _ left right | both _ _ left right => simp [occurs, Graph.freeSlots, left, right]
  | hide count _ ih => simpa only [occurs, Graph.mem_freeSlots_hide] using ih (slot + count)

abbrev Binding := Nat × GTerm

def obeys (bindings : List Binding) (values : Assignment) : Prop :=
  ∀ entry ∈ bindings, values entry.1 = entry.2

def answersAt (graph : Graph) (M : Interp) (calls : Name → PRel)
    (bindings : List Binding) : Set Assignment :=
  {values | obeys bindings values ∧ graph.holds M calls values}

/-- Restore a binding in the caller's scope. Local scopes continue to enter
their own assignments through `Assignment.enter`. -/
def setBinding (binding : Binding) (values : Assignment) : Assignment :=
  fun slot => if slot = binding.1 then binding.2 else values slot

@[simp] theorem setBinding_at (binding : Binding) (values : Assignment) :
    setBinding binding values binding.1 = binding.2 := by simp [setBinding]

theorem setBinding_other (binding : Binding) (values : Assignment) {slot : Nat}
    (h : slot ≠ binding.1) : setBinding binding values slot = values slot := by
  simp [setBinding, h]

theorem enter_setBinding (binding : Binding) (values : Assignment) {count : Nat}
    (locals : Fin count → GTerm) :
    (setBinding binding values).enter locals =
      setBinding (binding.1 + count, binding.2) (values.enter locals) := by
  funext slot
  by_cases hsmall : slot < count
  · have hne : slot ≠ binding.1 + count := by omega
    simp [Assignment.enter, hsmall, setBinding, hne]
  · have he : slot - count = binding.1 ↔ slot = binding.1 + count := by omega
    simp [Assignment.enter, hsmall, setBinding, he]

theorem holds_setBinding (graph : Graph) (M : Interp) (calls : Name → PRel)
    (binding : Binding) (values : Assignment) (h : occurs binding.1 graph = false) :
    graph.holds M calls (setBinding binding values) ↔ graph.holds M calls values := by
  apply graph.holds_congr
  intro slot hslot
  apply setBinding_other
  intro he
  rw [he] at hslot
  exact Bool.false_ne_true (h.symm.trans ((occurs_iff binding.1 graph).2 hslot))

/-- This key uses exact structural comparison of the ordered definitions,
sorts, graph, and bindings. It can be shared across callers in the same
compiled snapshot. -/
structure Key where
  definitions : List (Name × Graph)
  sorts : Sorts
  graph : Graph
  bindings : List Binding
  deriving DecidableEq, Repr

def Key.ofProgram (program : GraphProgram) (graph : Graph) (bindings : List Binding) : Key :=
  ⟨program.defs, program.sorts, graph, bindings⟩

/-- Include every graph restriction before deciding which caller slot can be
removed. -/
def Key.ofCompiled (compiled : CompiledQuery) (restrictions : Graph) (bindings : List Binding) : Key :=
  .ofProgram compiled.program (.both compiled.query restrictions) bindings

def Key.answers (key : Key) : Set Assignment :=
  let program : GraphProgram := ⟨key.definitions, key.sorts⟩
  let M := program.sorts.interp
  answersAt key.graph M (program.meaningAt M) key.bindings

/-- The unrestricted binary observation agrees with the normal compiled
query entry. -/
theorem Key.ofCompiled_pairs (compiled : CompiledQuery) :
    (fun values : Assignment => (values 0, values 1)) '' (Key.ofCompiled compiled .unit []).answers =
      compiled.pairs := by
  ext pair
  change (∃ values : Assignment,
      (obeys [] values ∧
        (.both compiled.query .unit : Graph).holds compiled.program.sorts.interp
          (compiled.program.meaningAt compiled.program.sorts.interp) values) ∧
        (values 0, values 1) = pair) ↔
    ∃ values : Assignment, values 0 = pair.1 ∧ values 1 = pair.2 ∧
      compiled.query.holds compiled.program.sorts.interp
        (compiled.program.meaningAt compiled.program.sorts.interp) values
  constructor
  · rintro ⟨values, ⟨_, hg, _⟩, he⟩
    exact ⟨values, congrArg Prod.fst he, congrArg Prod.snd he, hg⟩
  · rintro ⟨values, left, right, hg⟩
    exact ⟨values, ⟨by simp [obeys], hg, trivial⟩, Prod.ext left right⟩

theorem Key.compile_pairs (program : Program) (query : Rel) :
    (fun values : Assignment => (values 0, values 1)) ''
      (Key.ofCompiled (compile program query) .unit []).answers = program.pairs query :=
  (Key.ofCompiled_pairs (compile program query)).trans (RwLog.Optimized.compile_pairs program query)

structure Projection where
  key : Key
  caller : Binding
  deriving DecidableEq, Repr

private def atSlot (slot : Nat) (bindings : List Binding) : List Binding :=
  bindings.filter fun entry => entry.1 == slot

private def without (slot : Nat) (bindings : List Binding) : List Binding :=
  bindings.filter fun entry => entry.1 != slot

/-- Project a single caller binding. A second binding for the same slot
requires the caller to resolve it before using this projection. -/
private def dropBinding (key : Key) (slot : Nat) : Option Projection :=
  match atSlot slot key.bindings with
  | [binding] => some ⟨{ key with bindings := without slot key.bindings }, binding⟩
  | _ => none

def project (key : Key) (slot : Nat) : Option Projection :=
  if occurs slot key.graph then none else dropBinding key slot

/-- A liveness certificate is reusable for the same whole graph. Presence
of the certificate makes later occurrence scans unnecessary. -/
structure Certificate where
  graph : Graph
  slot : Nat
  untouched : occurs slot graph = false

def certify (graph : Graph) (slot : Nat) : Option Certificate :=
  if h : occurs slot graph = false then some ⟨graph, slot, h⟩ else none

def Certificate.apply (certificate : Certificate) (key : Key) : Option Projection :=
  if key.graph = certificate.graph then dropBinding key certificate.slot else none

theorem Certificate.apply_eq_project (certificate : Certificate) (key : Key)
    (h : key.graph = certificate.graph) :
    certificate.apply key = project key certificate.slot := by
  simp [Certificate.apply, project, h, certificate.untouched]

def restore (binding : Binding) (answers : Set Assignment) : Set Assignment :=
  setBinding binding '' answers

private theorem obligations_split (bindings : List Binding) (slot : Nat) (values : Assignment) :
    obeys bindings values ↔ obeys (atSlot slot bindings) values ∧ obeys (without slot bindings) values := by
  simp only [obeys, atSlot, without, List.mem_filter, beq_iff_eq, bne_iff_ne]
  constructor
  · intro h
    exact ⟨fun entry hmem => h entry hmem.1, fun entry hmem => h entry hmem.1⟩
  · rintro ⟨yes, no⟩ entry hmem
    by_cases h : entry.1 = slot
    · exact yes entry ⟨hmem, h⟩
    · exact no entry ⟨hmem, h⟩

private theorem caller_slot {slot : Nat} {bindings : List Binding} {binding : Binding}
    (h : atSlot slot bindings = [binding]) : binding.1 = slot := by
  have hm : binding ∈ atSlot slot bindings := by simp [h]
  exact beq_iff_eq.mp (List.mem_filter.mp hm).2

private theorem restore_obeys {slot : Nat} {bindings : List Binding} {binding : Binding}
    {values : Assignment} (hslot : binding.1 = slot) (h : obeys (without slot bindings) values) :
    obeys (without slot bindings) (setBinding binding values) := by
  intro entry hm
  have hne : entry.1 ≠ slot := bne_iff_ne.mp (List.mem_filter.mp hm).2
  rw [setBinding_other _ _ (hslot ▸ hne)]
  exact h entry hm

private theorem restore_answersAt (graph : Graph) (M : Interp) (calls : Name → PRel)
    (bindings : List Binding) (slot : Nat) (binding : Binding)
    (hlive : occurs slot graph = false) (hslot : atSlot slot bindings = [binding]) :
    restore binding (answersAt graph M calls (without slot bindings)) = answersAt graph M calls bindings := by
  have hs := caller_slot hslot
  have hg (values : Assignment) := holds_setBinding graph M calls binding values (hs.symm ▸ hlive)
  ext values
  constructor
  · rintro ⟨source, ⟨hrestr, hgraph⟩, rfl⟩
    refine ⟨(obligations_split bindings slot _).2 ⟨?_, restore_obeys hs hrestr⟩, (hg source).2 hgraph⟩
    rw [hslot]
    intro entry hm
    rw [List.mem_singleton.1 hm]
    exact setBinding_at binding source
  · rintro ⟨hrestr, hgraph⟩
    obtain ⟨hcaller, hkeep⟩ := (obligations_split bindings slot values).1 hrestr
    have hc : values binding.1 = binding.2 := hcaller binding (by simp [hslot])
    refine ⟨values, ⟨hkeep, hgraph⟩, ?_⟩
    funext i
    by_cases hi : i = binding.1
    · subst i
      exact (setBinding_at binding values).trans hc.symm
    · exact setBinding_other binding values hi

private theorem project_shape {key : Key} {slot : Nat} {p : Projection}
    (h : project key slot = some p) :
    p.key = { key with bindings := without slot key.bindings } ∧
      occurs slot key.graph = false ∧ atSlot slot key.bindings = [p.caller] := by
  unfold project dropBinding at h
  cases hh : occurs slot key.graph <;> simp only [hh, ↓reduceIte, Bool.false_eq_true] at h
  case true => contradiction
  split at h
  · rename_i binding hslot
    cases h
    exact ⟨rfl, rfl, hslot⟩
  · contradiction

/-- Exact full-demand restoration for arbitrary constraint and call
interpretations. The caller's original binding is present in every answer. -/
theorem project_exact_at {key : Key} {slot : Nat} {p : Projection}
    (h : project key slot = some p) (M : Interp) (calls : Name → PRel) :
    restore p.caller (answersAt p.key.graph M calls p.key.bindings) =
      answersAt key.graph M calls key.bindings := by
  obtain ⟨hkey, hlive, hcaller⟩ := project_shape h
  rw [hkey]
  exact restore_answersAt key.graph M calls key.bindings slot p.caller hlive hcaller

theorem project_exact {key : Key} {slot : Nat} {p : Projection} (h : project key slot = some p) :
    restore p.caller p.key.answers = key.answers := by
  obtain ⟨hkey, hlive, hcaller⟩ := project_shape h
  rw [hkey]
  exact restore_answersAt key.graph key.sorts.interp
    ((⟨key.definitions, key.sorts⟩ : GraphProgram).meaningAt key.sorts.interp)
    key.bindings slot p.caller hlive hcaller

theorem project_caller {key : Key} {slot : Nat} {p : Projection} (h : project key slot = some p) :
    p.caller.1 = slot ∧ p.caller ∈ key.bindings := by
  have hc := (project_shape h).2.2
  have hm : p.caller ∈ atSlot slot key.bindings := by simp [hc]
  exact ⟨caller_slot hc, (List.mem_filter.mp hm).1⟩

/-- The restored set may be observed on any interface, including an interface
which names the caller's slot. -/
theorem project_observe {key : Key} {slot : Nat} {p : Projection} (h : project key slot = some p)
    {Interface : Type} (index : Interface → Nat) :
    (fun values : Assignment => values ∘ index) '' (restore p.caller p.key.answers) =
    (fun values : Assignment => values ∘ index) '' key.answers := by
  rw [project_exact h]


abbrev Cache (Payload : Type) := List (Key × Payload)

def Cache.lookup {Payload : Type} (cache : Cache Payload) (key : Key) : Option Payload :=
  (cache.find? fun entry => decide (entry.1 = key)).map Prod.snd

def Cache.Exact {Payload : Type} (cache : Cache Payload) (meaning : Payload → Set Assignment) : Prop :=
  ∀ entry ∈ cache, meaning entry.2 = entry.1.answers

theorem Cache.lookup_exact {Payload : Type} {cache : Cache Payload} {meaning : Payload → Set Assignment}
    (hcache : cache.Exact meaning) {key : Key} {payload : Payload} (hit : cache.lookup key = some payload) :
    meaning payload = key.answers := by
  unfold Cache.lookup at hit
  obtain ⟨entry, hfind, hvalue⟩ := Option.map_eq_some_iff.mp hit
  have hkey := of_decide_eq_true (List.find?_some (p := fun entry : Key × Payload => decide (entry.1 = key)) hfind)
  have hden := hcache entry (List.mem_of_find?_eq_some hfind)
  rwa [hkey, hvalue] at hden

/-- A hit returns the shared payload together with this caller's untouched
binding. A miss preserves the usual option of evaluating the original key. -/
def cacheHit {Payload : Type} (cache : Cache Payload) (key : Key) (slot : Nat) :
    Option (Binding × Payload) := do
  let projected ← project key slot
  let payload ← cache.lookup projected.key
  pure (projected.caller, payload)

theorem cacheHit_exact {Payload : Type} {cache : Cache Payload} {meaning : Payload → Set Assignment}
    (hcache : cache.Exact meaning) {key : Key} {slot : Nat} {answer : Binding × Payload}
    (hit : cacheHit cache key slot = some answer) :
    restore answer.1 (meaning answer.2) = key.answers := by
  unfold cacheHit at hit
  cases hp : project key slot with
  | none => simp [hp] at hit
  | some projected =>
    cases hl : cache.lookup projected.key with
    | none => simp [hp, hl] at hit
    | some payload =>
      have he : (projected.caller, payload) = answer := by simpa [hp, hl] using hit
      subst answer
      rw [Cache.lookup_exact hcache hl, project_exact hp]

def cacheHitCertified {Payload : Type} (cache : Cache Payload) (key : Key) (certificate : Certificate) :
    Option (Binding × Payload) := do
  let projected ← certificate.apply key
  let payload ← cache.lookup projected.key
  pure (projected.caller, payload)

theorem cacheHitCertified_exact {Payload : Type} {cache : Cache Payload} {meaning : Payload → Set Assignment}
    (hcache : cache.Exact meaning) {key : Key} {certificate : Certificate} {answer : Binding × Payload}
    (hit : cacheHitCertified cache key certificate = some answer) :
    restore answer.1 (meaning answer.2) = key.answers := by
  have hgraph : key.graph = certificate.graph := by
    by_contra! hne
    simp [cacheHitCertified, Certificate.apply, hne] at hit
  apply cacheHit_exact hcache (slot := certificate.slot)
  simpa only [cacheHitCertified, certificate.apply_eq_project key hgraph, cacheHit] using hit

private def exampleProgram : GraphProgram := ⟨[], []⟩

private def exampleGraph : Graph :=
  .hide 1 (.both (.equation (.var 0) (.sym "local")) (.equation (.var 2) (.sym "start")))

private def exampleKey (caller : GTerm) : Key :=
  Key.ofProgram exampleProgram exampleGraph [(0, caller), (1, .sym "start")]

private def exampleProjected : Key :=
  Key.ofProgram exampleProgram exampleGraph [(1, .sym "start")]

private def exampleCache : Cache (List Binding) :=
  [(exampleProjected, exampleProjected.bindings)]

private def exampleMeaning (bindings : List Binding) : Set Assignment :=
  {values | obeys bindings values}

private theorem exampleGraph_holds (M : Interp) (calls : Name → PRel) (values : Assignment) :
    exampleGraph.holds M calls values ↔ values 1 = .sym "start" := by
  constructor
  · rintro ⟨locals, _, h⟩
    simpa [Graph.holds, Assignment.enter] using h
  · intro h
    refine ⟨fun _ => .sym "local", ?_⟩
    simp [Graph.holds, Assignment.enter, h]

private theorem exampleCache_exact : exampleCache.Exact exampleMeaning := by
  intro entry hmem
  have he : entry = (exampleProjected, exampleProjected.bindings) := List.mem_singleton.1 hmem
  rw [he]
  ext values
  change obeys exampleProjected.bindings values ↔
    obeys exampleProjected.bindings values ∧
      exampleGraph.holds exampleProgram.sorts.interp
        (exampleProgram.meaningAt exampleProgram.sorts.interp) values
  rw [exampleGraph_holds]
  exact ⟨fun h => ⟨h, h (1, .sym "start") (by simp [exampleProjected, Key.ofProgram])⟩, And.left⟩

#guard decide (project (exampleKey (.sym "first")) 0 = some ⟨exampleProjected, (0, .sym "first")⟩)
#guard decide (project (exampleKey (.sym "second")) 0 = some ⟨exampleProjected, (0, .sym "second")⟩)

#guard decide (cacheHit exampleCache (exampleKey (.sym "first")) 0 =
  some ((0, .sym "first"), exampleProjected.bindings))
#guard decide (cacheHit exampleCache (exampleKey (.sym "second")) 0 =
  some ((0, .sym "second"), exampleProjected.bindings))

private theorem example_reuse (caller : GTerm) :
    restore (0, caller) (exampleMeaning exampleProjected.bindings) = (exampleKey caller).answers := by
  exact cacheHit_exact exampleCache_exact (show cacheHit exampleCache (exampleKey caller) 0 =
    some ((0, caller), exampleProjected.bindings) by rfl)

private def exampleCertificate : Certificate :=
  ⟨exampleGraph, 0, by decide⟩

#guard decide ((certify exampleGraph 0).isSome = true)
#guard decide (cacheHitCertified exampleCache (exampleKey (.sym "first")) exampleCertificate =
  some ((0, .sym "first"), exampleProjected.bindings))
#guard decide (cacheHitCertified exampleCache (exampleKey (.sym "second")) exampleCertificate =
  some ((0, .sym "second"), exampleProjected.bindings))

private def alternate : Key :=
  { exampleKey (.sym "first") with
    graph := .choice exampleGraph (.equation (.var 0) (.sym "other"))
    bindings := [(0, .sym "first"), (1, .sym "away")] }

private def guarded : Key :=
  { exampleKey (.sym "first") with
    graph := .both exampleGraph (.domain (.app (.app (.sym neSym) (.var 0)) (.sym "second"))) }

#guard decide (project alternate 0 = none)
#guard decide (project guarded 0 = none)
#guard decide (exampleCertificate.apply alternate = none)

private def exampleValues (caller result : GTerm) : Assignment :=
  fun index => if index = 0 then caller else result

private theorem alternate_depends (M : Interp) (calls : Name → PRel) :
    alternate.graph.holds M calls (exampleValues (.sym "other") (.sym "away")) ∧
      ¬alternate.graph.holds M calls (exampleValues (.sym "first") (.sym "away")) := by
  change (exampleGraph.holds M calls _ ∨ _) ∧ ¬ (exampleGraph.holds M calls _ ∨ _)
  simp [exampleGraph_holds, Graph.holds, exampleValues]

private theorem guard_depends (calls : Name → PRel) :
    guarded.graph.holds exampleProgram.sorts.interp calls (exampleValues (.sym "first") (.sym "start")) ∧
      ¬guarded.graph.holds exampleProgram.sorts.interp calls (exampleValues (.sym "second") (.sym "start")) := by
  let M := exampleProgram.sorts.interp
  change (exampleGraph.holds M calls _ ∧ _) ∧ ¬ (exampleGraph.holds M calls _ ∧ _)
  simp [exampleGraph_holds, Graph.holds, exampleValues, Sorts.interp, Sorts.Holds]

end RwLog.Optimized.ParameterProjection
