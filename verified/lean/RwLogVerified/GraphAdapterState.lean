import RwLogVerified.GraphSpanDriver
import RwLogVerified.NativeValidationEntry
import RwLogVerified.ArenaInterning

/-! Exact state relations for the native map adapters used during graph compilation. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_native_graph RwLog

namespace RwLogVerified.GraphAdapterState

open GraphTermLowering GraphSpanDriver ArenaInterning

abbrev Nodes := List ArenaInterning.Node

def slotRead (seen : List Nat) (key : Nat) : Option Nat :=
  if key ∈ seen then some (seen.eraseDups.idxOf key) else none

/-- The native local map stores exactly the slots allocated by the visits already consumed. -/
def LocalsAt (seen : List Nat) (size : Nat) (lookup : Nat → Option Usize) : Prop :=
  size = seen.eraseDups.length ∧ ∀ key, (lookup key).map (fun v => v.val) = slotRead seen key

theorem LocalsAt.empty : LocalsAt [] 0 (fun _ => none) := by
  exact ⟨rfl, fun _ => rfl⟩

def FirstWrite {K : Type} (before after : K → Option Usize) (key : K) (fallback : Usize) : Prop :=
  after key = (before key).or (some fallback) ∧ ∀ q, q ≠ key → after q = before q

private theorem val_getD (old : Option Usize) (fallback : Usize) :
    (old.getD fallback).val = (old.map (fun x => x.val)).getD fallback.val := by
  cases old <;> rfl

private theorem first_or (old : Option Usize) (fallback : Usize) :
    old.or (some fallback) = some (old.getD fallback) := by
  cases old <;> rfl

theorem LocalsAt.slot_full {seen later : List Nat} {lookup : Nat → Option Usize}
    {size key : Usize} (known : LocalsAt seen size.val lookup) :
    ((lookup key.val).getD size).val = (seen ++ key.val :: later).eraseDups.idxOf key.val := by
  rw [val_getD]
  exact local_slot_matches_full seen later key.val size.val _ known.1 (known.2 key.val)

theorem LocalsAt.advance {seen : List Nat} {oldSize key : Usize} {nextSize : Nat}
    {old new : Nat → Option Usize} (known : LocalsAt seen oldSize.val old)
    (write : FirstWrite old new key.val oldSize)
    (size : nextSize = oldSize.val + (if (old key.val).isSome then 0 else 1)) :
    LocalsAt (seen ++ [key.val]) nextSize new := by
  obtain ⟨afterLayout, _, preserved⟩ := GraphLowering.local_slot_first_occurrence seen key.val
  have emitted := known.slot_full (later := []) (key := key)
  constructor
  · have hit := known.2 key.val
    simp only [slotRead] at hit
    rw [size, known.1, afterLayout]
    by_cases seenIt : key.val ∈ seen
    · rw [ite_eq_left seenIt] at hit ⊢
      cases h : old key.val <;> simp [h] at hit ⊢
    · rw [ite_eq_right seenIt] at hit ⊢
      cases h : old key.val <;> simp [h] at hit ⊢
  · intro q
    by_cases eq : q = key.val
    · subst q
      rw [write.1, first_or, Option.map_some, emitted]
      simp [slotRead]
    · rw [write.2 q eq, known.2 q]
      have qMem : q ∈ seen ++ [key.val] ↔ q ∈ seen := by simp [eq]
      by_cases found : q ∈ seen
      · simp [slotRead, qMem, found, preserved q found]
      · simp [slotRead, qMem, found]

def DirectoryAt (roots : Roots) (lookup : Name → Option Usize) : Prop := ∀ decl, lookup decl = roots.lookup decl

theorem DirectoryAt.empty : DirectoryAt [] (fun _ => none) := fun _ => rfl

theorem DirectoryAt.remember {roots : Roots} {before after : Name → Option Usize} {decl : Name} {pc : Usize}
    (known : DirectoryAt roots before) (write : FirstWrite before after decl pc) :
    DirectoryAt (roots ++ [(decl, pc)]) after := by
  intro q
  rw [List.lookup_append]
  by_cases eq : q = decl
  · subst q
    rw [write.1, known]
    simp
  · rw [write.2 q eq, known]
    have mismatch : (q == decl) = false := beq_eq_false_iff_ne.mpr eq
    simp [List.lookup_cons, mismatch]

/-- Pattern decoding uses the slots stored in the graph arena, without unfolding substitutions. -/
inductive PatternAt (nodes : Nodes) (names : List Sym) : Usize → Pat → Prop where
  | var {id slot : Usize} : nodes[id.val]? = some (.Var slot) → PatternAt nodes names id (.var slot.val)
  | sym {id code : Usize} {label : Sym} : nodes[id.val]? = some (.Sym code) →
      names[code.val]? = some label → PatternAt nodes names id (.sym label)
  | app {id left right : Usize} {a b : Pat} : nodes[id.val]? = some (.App left right) →
      left.val < id.val → right.val < id.val → PatternAt nodes names left a → PatternAt nodes names right b →
      PatternAt nodes names id (.app a b)

private theorem prefix_read {T : Type} {old new : List T} (ext : old <+: new) {i : Nat} {x : T}
    (read : old[i]? = some x) : new[i]? = some x := by
  obtain ⟨suffix, rfl⟩ := ext
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose, read]

theorem PatternAt.extend {nodes next : Nodes} {names nextNames : List Sym} {id : Usize} {pat : Pat}
    (known : PatternAt nodes names id pat) (nodePrefix : nodes <+: next) (namePrefix : names <+: nextNames) :
    PatternAt next nextNames id pat := by
  induction known with
  | var read => exact .var (prefix_read nodePrefix read)
  | sym read spelling => exact .sym (prefix_read nodePrefix read) (prefix_read namePrefix spelling)
  | app read hl hr _ _ left right => exact .app (prefix_read nodePrefix read) hl hr left right

theorem PatternAt.in_bounds {nodes : Nodes} {names : List Sym} {id : Usize} {pat : Pat}
    (known : PatternAt nodes names id pat) : id.val < nodes.length := by
  cases known with
  | var read | sym read _ | app read _ _ _ _ => exact (List.getElem?_eq_some_iff.mp read).choose


theorem PatternAt.unique {nodes : Nodes} {names : List Sym} {id : Usize} {a b : Pat}
    (left : PatternAt nodes names id a) (right : PatternAt nodes names id b) : a = b := by
  induction left generalizing b with
  | var read =>
    cases right with
    | var observed =>
      cases rwlog_native_graph.rwlog_term.view.Node.Var.inj (Option.some.inj (read.symm.trans observed))
      rfl
    | sym observed _ => simp [read] at observed
    | app observed _ _ _ _ => simp [read] at observed
  | sym read named =>
    cases right with
    | var observed => simp [read] at observed
    | sym observed spelling =>
      cases rwlog_native_graph.rwlog_term.view.Node.Sym.inj (Option.some.inj (read.symm.trans observed))
      rw [Option.some.inj (named.symm.trans spelling)]
    | app observed _ _ _ _ => simp [read] at observed
  | app read _ _ _ _ leftIH rightIH =>
    cases right with
    | var observed => simp [read] at observed
    | sym observed _ => simp [read] at observed
    | app observed _ _ one two =>
      obtain ⟨rfl, rfl⟩ := rwlog_native_graph.rwlog_term.view.Node.App.inj (Option.some.inj (read.symm.trans observed))
      exact congrArg₂ Term.app (leftIH one) (rightIH two)

structure StorageModel (S : Type) where
  nodes : S → Nodes
  spellings : S → List Sym
  nodeIndex : S → ArenaInterning.Node → Option Usize
  symbolIndex : S → Sym → Option Usize
  localIndex : S → Nat → Option Usize
  localSize : S → Nat
  directory : S → Name → Option Usize
  footprint : S → Nat
  validNames : S → Prop

namespace StorageModel

variable {S : Type} (m : StorageModel S)

def ArenaAt (state : S) : Prop :=
  IndexAt id (m.nodes state) (m.nodeIndex state) ∧
    IndexAt id (m.spellings state) (m.symbolIndex state) ∧ Ranked (m.nodes state) ∧ m.validNames state

def Rep (state : S) (id : Usize) (pat : Pat) : Prop := PatternAt (m.nodes state) (m.spellings state) id pat

/-- Every emitted term operand has a unique mathematical pattern. Unused addresses are arbitrary. -/
theorem decoder_exists (state : S) : ∃ term, DecodesTerms m.Rep state term := by
  classical
  let term : Usize → Pat := fun id =>
    if h : ∃ pattern, m.Rep state id pattern then Classical.choose h else .var 0
  refine ⟨term, ?_⟩
  intro id pat known
  have h : ∃ pattern, m.Rep state id pattern := ⟨pat, known⟩
  have choice := Classical.choose_spec h
  simpa only [term, dite_eq_left h] using PatternAt.unique choice known

def Valid (roots : Roots) (state : S) : Prop := m.ArenaAt state ∧ DirectoryAt roots (m.directory state)

def Scope (roots : Roots) (raw : source.Span) (state : S) (pending : List Usize) : Prop :=
  m.Valid roots state ∧ ∃ visited : List Usize, spanKeys raw = visited ++ pending ∧
    LocalsAt (visited.map (fun key => key.val)) (m.localSize state) (m.localIndex state)

def SameArena (old new : S) : Prop :=
  m.nodes new = m.nodes old ∧ m.spellings new = m.spellings old ∧
    m.nodeIndex new = m.nodeIndex old ∧ m.symbolIndex new = m.symbolIndex old ∧
    (m.validNames new ↔ m.validNames old)

def SameLocals (old new : S) : Prop := m.localSize new = m.localSize old ∧ m.localIndex new = m.localIndex old

def ArenaExtends (old new : S) : Prop := m.nodes old <+: m.nodes new ∧ m.spellings old <+: m.spellings new

theorem SameArena.valid {old new : S} (same : m.SameArena old new) (valid : m.ArenaAt old) : m.ArenaAt new := by
  obtain ⟨nodes, names, termIndex, symbolIndex, validNames⟩ := same
  simpa only [ArenaAt, nodes, names, termIndex, symbolIndex, validNames] using valid

theorem SameArena.extends {old new : S} (same : m.SameArena old new) : m.ArenaExtends old new :=
  ⟨⟨[], by simp [same.1]⟩, ⟨[], by simp [same.2.1]⟩⟩

theorem ArenaExtends.refl (state : S) : m.ArenaExtends state state := ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩

theorem ArenaExtends.trans {a b c : S} (first : m.ArenaExtends a b) (second : m.ArenaExtends b c) :
    m.ArenaExtends a c := ⟨first.1.trans second.1, first.2.trans second.2⟩

theorem ArenaExtends.preserves {old new : S} (ext : m.ArenaExtends old new) : Preserves m.Rep old new :=
  fun _ _ encoded => encoded.extend ext.1 ext.2

theorem LocalsAt.frame {old new : S} {seen : List Nat} (known : LocalsAt seen (m.localSize old) (m.localIndex old))
    (same : m.SameLocals old new) : LocalsAt seen (m.localSize new) (m.localIndex new) := by
  simpa only [same.1, same.2] using known

theorem Scope.frame {roots : Roots} {raw : source.Span} {old new : S} {pending : List Usize}
    (known : m.Scope roots raw old pending) (arena : m.ArenaAt new)
    (locals : m.SameLocals old new) (dir : m.directory new = m.directory old) : m.Scope roots raw new pending := by
  obtain ⟨⟨_, directory⟩, visited, order, slots⟩ := known
  rw [← dir] at directory
  exact ⟨⟨arena, directory⟩, visited, order, LocalsAt.frame m slots locals⟩

end StorageModel

abbrev NodeWritten {S : Type} (m : StorageModel S) (st : S)
    (requested : ArenaInterning.Node) (out : Usize × S) : Prop :=
  m.ArenaAt out.2 ∧ (m.nodes out.2)[out.1.val]? = some requested ∧
    (m.nodes st) <+: m.nodes out.2 ∧ (m.nodes out.2).length ≤ (m.nodes st).length + 1 ∧
    m.spellings out.2 = m.spellings st ∧ m.SameLocals st out.2 ∧ m.directory out.2 = m.directory st ∧
    m.footprint out.2 ≤ m.footprint st + 1

abbrev NameWritten {S : Type} (m : StorageModel S) (st : S)
    (spelling : Sym) (out : Usize × S) : Prop :=
  m.ArenaAt out.2 ∧ (m.spellings out.2)[out.1.val]? = some spelling ∧
    (m.spellings st) <+: m.spellings out.2 ∧ (m.spellings out.2).length ≤ (m.spellings st).length + 1 ∧
    m.nodes out.2 = m.nodes st ∧ m.SameLocals st out.2 ∧ m.directory out.2 = m.directory st ∧
    m.footprint out.2 ≤ m.footprint st + 1

/-- Exact preconditions and effects of the live storage adapters. Each write
    consumes at most one unit of the measured footprint. -/
structure CorrectStorage {S : Type} (ops : adapter.Storage S) (m : StorageModel S) : Prop where
  size : ∀ st, ops.local_size st ⦃ out => out.val = m.localSize st ⦄
  entry : ∀ st key option, m.footprint st < Usize.max → ops.local_entry st key option ⦃ out =>
    out.1 = (m.localIndex st key.val).getD option ∧
    FirstWrite (m.localIndex st) (m.localIndex out.2) key.val option ∧
    m.localSize out.2 = m.localSize st + (if (m.localIndex st key.val).isSome then 0 else 1) ∧
    m.SameArena st out.2 ∧ m.directory out.2 = m.directory st ∧ m.footprint out.2 ≤ m.footprint st + 1 ⦄
  reset : ∀ st, ops.new_locals st ⦃ out =>
    m.localSize out = 0 ∧ m.localIndex out = (fun _ => none) ∧
      m.SameArena st out ∧ m.directory out = m.directory st ∧ m.footprint out ≤ m.footprint st ⦄
  lookup : ∀ st decl, ops.named_root st decl ⦃ out => out = m.directory st decl ⦄
  remember : ∀ st decl pc, m.footprint st < Usize.max → ops.record_first st decl pc ⦃ out =>
    FirstWrite (m.directory st) (m.directory out) decl pc ∧ m.SameArena st out ∧
      m.footprint out ≤ m.footprint st + 1 ⦄
  node : ∀ st requested, m.ArenaAt st → ChildrenBefore requested (m.nodes st).length →
    m.footprint st < Usize.max → ops.intern_node st requested ⦃ out => NodeWritten m st requested out ⦄
  symbol : ∀ st spelling, m.ArenaAt st →
    (NativeValidationEntry.nameBytes spelling).length ≤ Usize.max → m.footprint st < Usize.max →
    ops.intern_name st spelling ⦃ out => NameWritten m st spelling out ⦄
  ports : ∀ st pc left right, m.footprint st < Usize.max → ops.note_ports st pc left right ⦃ out =>
    m.SameArena st out ∧ m.directory out = m.directory st ∧ m.footprint out ≤ m.footprint st + 1 ⦄
  boundary : ∀ st pc slot, m.footprint st < Usize.max → ops.note_boundary st pc slot ⦃ out =>
    m.SameArena st out ∧ m.directory out = m.directory st ∧ m.footprint out ≤ m.footprint st + 1 ⦄

/-- Carry an initial spelling prefix through the existing arena validity relation. -/
def StorageModel.trackSpellings {S : Type} (m : StorageModel S) (issued : List Sym) : StorageModel S :=
  { m with validNames := fun st => m.validNames st ∧ issued <+: m.spellings st }

private theorem StorageModel.ArenaAt.trackSpellings {S : Type} {m : StorageModel S}
    {issued : List Sym} {st : S} (valid : m.ArenaAt st) (kept : issued <+: m.spellings st) :
    (m.trackSpellings issued).ArenaAt st :=
  ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2, kept⟩

private theorem StorageModel.ArenaAt.withoutTrackedSpellings {S : Type} {m : StorageModel S}
    {issued : List Sym} {st : S} (valid : (m.trackSpellings issued).ArenaAt st) : m.ArenaAt st :=
  ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1⟩

private theorem StorageModel.SameArena.trackSpellings {S : Type} {m : StorageModel S}
    {issued : List Sym} {old new : S} (same : m.SameArena old new) :
    (m.trackSpellings issued).SameArena old new := by
  obtain ⟨nodes, names, termIndex, symbolIndex, validNames⟩ := same
  refine ⟨nodes, names, termIndex, symbolIndex, ?_⟩
  change (m.validNames new ∧ issued <+: m.spellings new) ↔ (m.validNames old ∧ issued <+: m.spellings old)
  rw [names, validNames]

/-- An unchanged arena keeps the issued names, and interning can only append to them. -/
theorem CorrectStorage.trackSpellings {S : Type} {ops : adapter.Storage S} {m : StorageModel S}
    (exactOps : CorrectStorage ops m) (issued : List Sym) : CorrectStorage ops (m.trackSpellings issued) where
  size := exactOps.size
  entry st key option room := WP.spec_mono (exactOps.entry st key option room) fun _
    ⟨slot, first, size, arena, directory, footprint⟩ =>
      ⟨slot, first, size, arena.trackSpellings, directory, footprint⟩
  reset st := WP.spec_mono (exactOps.reset st) fun _ ⟨size, locals, arena, directory, footprint⟩ =>
    ⟨size, locals, arena.trackSpellings, directory, footprint⟩
  lookup := exactOps.lookup
  remember st declaration address room := WP.spec_mono (exactOps.remember st declaration address room) fun _
    ⟨first, arena, footprint⟩ => ⟨first, arena.trackSpellings, footprint⟩
  node st requested valid children room := by
    apply WP.spec_mono (exactOps.node st requested valid.withoutTrackedSpellings children room)
    rintro ⟨handle, next⟩ ⟨live, read, kept, size, names, locals, directory, footprint⟩
    have issuedKept : issued <+: m.spellings next := names.symm ▸ valid.2.2.2.2
    exact ⟨live.trackSpellings issuedKept, read, kept, size, names, locals, directory, footprint⟩
  symbol st spelling valid bytes room := by
    apply WP.spec_mono (exactOps.symbol st spelling valid.withoutTrackedSpellings bytes room)
    rintro ⟨handle, next⟩ ⟨live, read, kept, size, nodes, locals, directory, footprint⟩
    exact ⟨live.trackSpellings (valid.2.2.2.2.trans kept), read, kept, size, nodes, locals, directory, footprint⟩
  ports st address left right room := WP.spec_mono (exactOps.ports st address left right room) fun _
    ⟨arena, directory, footprint⟩ => ⟨arena.trackSpellings, directory, footprint⟩
  boundary st address slot room := WP.spec_mono (exactOps.boundary st address slot room) fun _
    ⟨arena, directory, footprint⟩ => ⟨arena.trackSpellings, directory, footprint⟩

end RwLogVerified.GraphAdapterState
