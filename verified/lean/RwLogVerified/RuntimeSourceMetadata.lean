import RwLogVerified.RuntimeMetadata

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result ControlFlow rwlog_native_graph
open Aeneas.Std.alloc.vec (Vec)

def SlotsSized : demand.Slots → Prop
  | .Known _ count => count.val ≤ 3
  | .Unknown => True

theorem contains_slot_spec (data : Array Usize 3#usize) (count slot : Usize)
    (normal : count.val ≤ 3) :
    demand.contains_slot data count slot ⦃ found => found = true → 0 < count.val ⦄ := by
  unfold demand.contains_slot demand.contains_slot_loop
  apply loop.spec_decr_nat (fun index : Usize => count.val - index.val) (fun _ => True)
  · intro index _
    unfold demand.contains_slot_loop.body
    split
    · step with Array.index_usize_spec data index (by scalar_tac)
      split
      · rw [WP.spec_ok]
        intro _
        scalar_tac
      · step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac)
        scalar_tac
    · rw [WP.spec_ok]
      simp
  · trivial

private theorem union_loop_spec (a b : Array Usize 3#usize) (aCount bCount : Usize)
    (aNormal : aCount.val ≤ 3) (bNormal : bCount.val ≤ 3) :
    demand.Slots.union_loop a aCount b bCount 0#usize ⦃ output =>
      SlotsSized output ∧ (IsGround output = true ↔ aCount.val = 0 ∧ bCount.val = 0) ⦄ := by
  unfold demand.Slots.union_loop
  apply loop.spec_decr_nat
    (fun s : Array Usize 3#usize × Usize × Usize => bCount.val - s.2.2.val)
    (fun s => s.2.1.val ≤ 3 ∧ s.2.2.val ≤ bCount.val ∧
      (s.2.1.val = 0 ↔ aCount.val = 0 ∧ s.2.2.val = 0))
  · rintro ⟨data, count, index⟩ ⟨normal, visited, ground⟩
    dsimp only at normal visited ground ⊢
    unfold demand.Slots.union_loop.body
    split
    · step with Array.index_usize_spec b index (by scalar_tac) as ⟨slot, _⟩
      step with contains_slot_spec data count slot normal as ⟨found, positive⟩
      split
      · rename_i accepted
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, actual⟩
        refine ⟨normal, by scalar_tac, ?_, by scalar_tac⟩
        have nonzero := positive accepted
        scalar_tac
      · simp only [Array.to_slice, Std.lift, bind_ok]
        split
        · rw [WP.spec_ok]
          simp only [SlotsSized, IsGround, Bool.false_eq_true, false_iff, true_and]
          scalar_tac
        · rename_i plenty
          have room : count.val < 3 := by
            have eq : (Slice.len (Slice.from data.val (by scalar_tac))).val = 3 := by simp
            by_contra notRoom
            apply plenty
            apply UScalar.eq_of_val_eq
            omega
          step with Array.update_spec (v := data) (i := count) (x := slot) (by scalar_tac)
          step with Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac) as ⟨countNext, changed⟩
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨indexNext, advanced⟩
          refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
          scalar_tac
    · rw [WP.spec_ok]
      simp only [SlotsSized, IsGround, beq_iff_eq]
      have done : index.val = bCount.val := by scalar_tac
      exact ⟨normal, done ▸ ground⟩
  · refine ⟨aNormal, ?_, ?_⟩
    · scalar_tac
    · simp

/-- Even when a finite nonempty slot summary needs to widen, groundness
is exactly the conjunction of the two inputs' groundness flags. -/
theorem slot_union_spec (first second : demand.Slots)
    (fnorm : SlotsSized first) (snorm : SlotsSized second) :
    demand.Slots.union first second ⦃ result =>
      SlotsSized result ∧ (IsGround result = true ↔ IsGround first = true ∧ IsGround second = true) ⦄ := by
  cases first <;> cases second <;> simp only [demand.Slots.union]
  · rename_i a ac b bc
    simpa only [IsGround, beq_iff_eq] using union_loop_spec a b ac bc fnorm snorm
  · simp [WP.spec_ok, SlotsSized, IsGround]
  · simp [WP.spec_ok, SlotsSized, IsGround]
  · simp [WP.spec_ok, SlotsSized, IsGround]

end RwLogVerified.RuntimeMetadata

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result ControlFlow rwlog_native_graph RwLog
open Aeneas.Std.alloc.vec (Vec)

abbrev RawNode := rwlog_native_graph.rwlog_term.view.Node

structure OrderedArena (terms : Slice RawNode) (pattern : Nat → Pat) : Prop where
  variable_at : ∀ (pc : Nat) (slot : Usize), terms.val[pc]? = some (.Var slot) →
    pattern pc = .var slot.val
  symbol : ∀ (pc : Nat) (symbol : Usize), terms.val[pc]? = some (.Sym symbol) →
    ∃ spelling, pattern pc = .sym spelling
  application : ∀ (pc : Nat) (left right : Usize), terms.val[pc]? = some (.App left right) →
    left.val < pc ∧ right.val < pc ∧ pattern pc = .app (pattern left.val) (pattern right.val)

def TermSlotAt (pattern : Nat → Pat) (pc : Nat) (info : demand.Slots) : Prop :=
  SlotsSized info ∧ (IsGround info = true ↔ (pattern pc).vars = [])

def SlotReadout (pattern : Nat → Pat) (records : List demand.Slots) : Prop :=
  ∀ (pc : Nat) (info : demand.Slots), records[pc]? = some info → TermSlotAt pattern pc info

private theorem append_slot {pattern : Nat → Pat} {records : List demand.Slots} {last : demand.Slots}
    (before : SlotReadout pattern records) (after : TermSlotAt pattern records.length last) :
    SlotReadout pattern (records ++ [last]) := by
  intro pc info read
  by_cases below : pc < records.length
  · exact before pc info ((List.getElem?_append_left below).symm ▸ read)
  · have present := (List.getElem?_eq_some_iff.mp read).1
    have atEnd : pc = records.length := by simp at present; omega
    subst pc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at read
    simpa using (Option.some.inj read : last = info) ▸ after

private theorem read_slot (pattern : Nat → Pat) (records : Slice demand.Slots) (id : Usize)
    (valid : SlotReadout pattern records.val) (bounds : id.val < records.val.length) :
    plan.read_slots records id ⦃ info => TermSlotAt pattern id.val info ⦄ := by
  unfold plan.read_slots
  apply WP.spec_mono (Slice.index_usize_spec records id bounds)
  intro value eq
  exact valid id.val value (List.getElem?_eq_some_iff.mpr ⟨bounds, eq.symm⟩)

theorem term_slots_spec (terms : Slice RawNode) (pattern : Nat → Pat) (arena : OrderedArena terms pattern) :
    plan.term_slots terms ⦃ output => output.val.length = terms.val.length ∧ SlotReadout pattern output.val ⦄ := by
  unfold plan.term_slots plan.term_slots_loop
  apply loop.spec_decr_nat (fun s : Vec demand.Slots × Usize => terms.val.length - s.2.val)
    (fun s => s.2.val ≤ terms.val.length ∧ s.1.val.length = s.2.val ∧ SlotReadout pattern s.1.val)
  · rintro ⟨saved, pc⟩ ⟨within, size, valid⟩
    dsimp only at within size valid ⊢
    unfold plan.term_slots_loop.body
    dsimp only
    split
    · have present : pc.val < terms.val.length := by scalar_tac
      have readTerm : plan.read_term terms pc ⦃ raw => terms.val[pc.val]? = some raw ⦄ :=
        WP.spec_mono (Slice.index_usize_spec terms pc present) (fun _ equality =>
          List.getElem?_eq_some_iff.mpr ⟨present, equality.symm⟩)
      step with readTerm as ⟨raw, read⟩
      have atTerm : (match raw with
          | .Var slot => demand.Slots.one slot
          | .Sym _ => ok demand.Slots.EMPTY
          | .App left right => do
            let a ← plan.read_slots (Vec.deref saved) left
            let b ← plan.read_slots (Vec.deref saved) right
            demand.Slots.union a b) ⦃ out => TermSlotAt pattern pc.val out ⦄ := by
        cases raw with
        | Var slot =>
          simp [demand.Slots.one, WP.spec_ok, TermSlotAt, SlotsSized, IsGround, Term.vars,
            arena.variable_at pc.val slot read]
        | Sym code =>
          obtain ⟨sym, decoded⟩ := arena.symbol pc.val code read
          simp [demand.Slots.EMPTY, WP.spec_ok, TermSlotAt, SlotsSized, IsGround, Term.vars, decoded]
        | App left right =>
          obtain ⟨leftOlder, rightOlder, exactApp⟩ := arena.application pc.val left right read
          have old : SlotReadout pattern (Vec.deref saved).val := by simpa [Vec.deref] using valid
          dsimp only
          step with read_slot pattern (Vec.deref saved) left old (by simpa [Vec.deref, size] using leftOlder) as ⟨a, aok⟩
          step with read_slot pattern (Vec.deref saved) right old (by simpa [Vec.deref, size] using rightOlder) as ⟨b, bok⟩
          apply WP.spec_mono (slot_union_spec a b aok.1 bok.1)
          intro out report
          exact ⟨report.1, by rw [report.2, aok.2, bok.2, exactApp, Term.vars, List.append_eq_nil_iff]⟩
      step with atTerm as ⟨info, certified⟩
      step with Vec.push_spec saved info (by scalar_tac) as ⟨extended, appended⟩
      step with Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac) as ⟨next, increment⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [appended, List.length_append, List.length_singleton, size]
        scalar_tac
      · rw [appended]
        exact append_slot valid (size.symm ▸ certified)
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, valid⟩
  · exact ⟨by simp, rfl, by simp [SlotReadout, Vec.with_capacity]⟩

end RwLogVerified.RuntimeMetadata

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result rwlog_native_graph RwLog
open RwLog.Runtime GroundSummary

/-- Hash-consed term and symbol indexes identify raw handles by their payload.
The native graph and standalone term extraction have distinct types. -/
structure GroundIndexes (terms : Slice RawNode) (symbol : Nat → Sym) : Prop where
  terms_unique : ∀ (left right : Usize) (raw : RawNode),
    terms.val[left.val]? = some raw → terms.val[right.val]? = some raw → left = right
  symbols_unique : ∀ (left right a b : Usize), terms.val[left.val]? = some (.Sym a) →
    terms.val[right.val]? = some (.Sym b) → symbol a.val = symbol b.val → a = b

private theorem symbol_at {terms : Slice RawNode} {pattern : Nat → Pat} {symbol : Nat → Sym}
    (arena : OrderedArena terms pattern)
    (spellings : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (id : Usize) (inRange : id.val < terms.val.length) {spelling : Sym}
    (interpreted : pattern id.val = .sym spelling) :
    ∃ code, terms.val[id.val]? = some (.Sym code) ∧ symbol code.val = spelling := by
  have read : terms.val[id.val]? = some terms.val[id.val] := List.getElem?_eq_getElem inRange
  generalize rawAt : terms.val[id.val] = raw at read
  cases raw with
  | Var slot =>
    rw [arena.variable_at _ _ read] at interpreted
    cases interpreted
  | Sym code =>
    rw [spellings _ _ read] at interpreted
    exact ⟨code, read, Term.sym.inj interpreted⟩
  | App left right =>
    rw [(arena.application _ _ _ read).2.2] at interpreted
    cases interpreted

private theorem application_at {terms : Slice RawNode} {pattern : Nat → Pat}
    (arena : OrderedArena terms pattern) (id : Usize) (inRange : id.val < terms.val.length)
    {first second : Pat} (interpreted : pattern id.val = .app first second) :
    ∃ left right, terms.val[id.val]? = some (.App left right) ∧ left.val < id.val ∧ right.val < id.val ∧
      pattern left.val = first ∧ pattern right.val = second := by
  have read : terms.val[id.val]? = some terms.val[id.val] := List.getElem?_eq_getElem inRange
  generalize rawAt : terms.val[id.val] = raw at read
  cases raw with
  | Var slot =>
    rw [arena.variable_at _ _ read] at interpreted
    cases interpreted
  | Sym sym =>
    obtain ⟨spelling, decoded⟩ := arena.symbol _ _ read
    rw [decoded] at interpreted
    cases interpreted
  | App left right =>
    obtain ⟨ltLeft, ltRight, decoded⟩ := arena.application _ _ _ read
    rw [decoded] at interpreted
    exact ⟨left, right, read, ltLeft, ltRight, Term.app.inj interpreted⟩

private theorem closed_handle_unique (terms : Slice RawNode) (pattern : Nat → Pat) (symbol : Nat → Sym)
    (arena : OrderedArena terms pattern)
    (spellings : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (canonical : GroundIndexes terms symbol)
    (value : Pat) (closed : value.vars = []) (left right : Usize)
    (boundsL : left.val < terms.val.length) (boundsR : right.val < terms.val.length)
    (leftAt : pattern left.val = value) (rightAt : pattern right.val = value) :
    left = right := by
  induction value generalizing left right with
  | var v => simp [Term.vars] at closed
  | sym spelling =>
    obtain ⟨a, rawL, nameL⟩ := symbol_at arena spellings left boundsL leftAt
    obtain ⟨b, rawR, nameR⟩ := symbol_at arena spellings right boundsR rightAt
    have same := canonical.symbols_unique left right a b rawL rawR (nameL.trans nameR.symm)
    subst b
    exact canonical.terms_unique left right _ rawL rawR
  | app first second ihF ihS =>
    obtain ⟨fClosed, sClosed⟩ := List.append_eq_nil_iff.mp closed
    obtain ⟨a, b, rawL, atA, atB, exactA, exactB⟩ := application_at arena left boundsL leftAt
    obtain ⟨c, d, rawR, atC, atD, exactC, exactD⟩ := application_at arena right boundsR rightAt
    have sameF := ihF fClosed a c (Nat.lt_trans atA boundsL) (Nat.lt_trans atC boundsR) exactA exactC
    have sameS := ihS sClosed b d (Nat.lt_trans atB boundsL) (Nat.lt_trans atD boundsR) exactB exactD
    subst c
    subst d
    exact canonical.terms_unique left right _ rawL rawR

private theorem rebuild_ground_pattern (pattern : Pat) (σ : Nat → GTerm)
    (closed : pattern.vars = []) :
    pattern = (pattern.bind σ).rename Empty.elim := by
  induction pattern with
  | var v => simp [Term.vars] at closed
  | sym s => rfl
  | app l r ihL ihR =>
    obtain ⟨closedL, closedR⟩ := List.append_eq_nil_iff.mp closed
    exact congrArg₂ Term.app (ihL closedL) (ihR closedR)

private theorem closed_of_constant (pattern : Pat) (ground : GTerm)
    (constant : GroundAt pattern ground) : pattern.vars = [] := by
  induction pattern generalizing ground with
  | var v =>
    have first := constant (fun _ => .sym "left")
    have second := constant (fun _ => .sym "right")
    have equality := first.trans second.symm
    exact ((by decide : ("left" : String) ≠ "right") (Term.sym.inj equality)).elim
  | sym s => rfl
  | app l r ihL ihR =>
    let baseline : RwLog.Optimized.Assignment := fun _ => .sym ""
    have same (σ : RwLog.Optimized.Assignment) :
        Term.app (l.bind σ) (r.bind σ) = Term.app (l.bind baseline) (r.bind baseline) :=
      (constant σ).trans (constant baseline).symm
    have closedL := ihL (l.bind baseline) (fun σ => (Term.app.inj (same σ)).1)
    have closedR := ihR (r.bind baseline) (fun σ => (Term.app.inj (same σ)).2)
    simp [Term.vars, closedL, closedR]

/-- A ground-ID comparison is justified by the arena's checked
hash-consing indexes and the decoded variable-free handle. -/
theorem canonical_ground_id (terms : Slice RawNode) (pattern : Nat → Pat) (symbol : Nat → Sym)
    (arena : OrderedArena terms pattern)
    (spellings : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (canonical : GroundIndexes terms symbol)
    (absent : ∀ id, terms.val.length ≤ id → pattern id = .var 0)
    (left right : Usize) (a b : GTerm)
    (groundL : GroundAt (pattern left.val) a) (groundR : GroundAt (pattern right.val) b)
    (same : a = b) : left = right := by
  have closedL := closed_of_constant _ _ groundL
  have closedR := closed_of_constant _ _ groundR
  have boundL : left.val < terms.val.length := by
    by_contra! invalid
    simp [absent _ invalid, Term.vars] at closedL
  have boundR : right.val < terms.val.length := by
    by_contra! invalid
    simp [absent _ invalid, Term.vars] at closedR
  let σ : RwLog.Optimized.Assignment := fun _ => .sym ""
  have equalPat : pattern left.val = pattern right.val := by
    calc
      pattern left.val = a.rename Empty.elim := by
        rw [← groundL σ]
        exact rebuild_ground_pattern _ σ closedL
      _ = b.rename Empty.elim := congrArg (Term.rename Empty.elim) same
      _ = pattern right.val := by
        rw [← groundR σ]
        exact (rebuild_ground_pattern _ σ closedR).symm
  exact closed_handle_unique terms pattern symbol arena spellings canonical (pattern left.val) closedL
    left right boundL boundR rfl equalPat.symm

end RwLogVerified.RuntimeMetadata

namespace RwLogVerified.RuntimeMetadata

open Aeneas Aeneas.Std Result rwlog_native_graph RwLog
open RwLog.Runtime GroundSummary
open Aeneas.Std.alloc.vec (Vec)

structure SourceTape (decoded : DecodedPlan) (pattern : Nat → Pat)
    (terms : Slice RawNode) (nodes : Slice plan.Instruction) : Prop where
  instruction : ∀ (pc : Nat) (code : plan.Instruction), nodes.val[pc]? = some code →
    decoded.nodes[pc]? = some (DecodeInstruction (fun id => pattern id.val) code)
  bounds : ∀ (pc : Nat) (code : plan.Instruction), nodes.val[pc]? = some code →
    match code with
    | .Equation left right => left.val < terms.val.length ∧ right.val < terms.val.length
    | .Choice left right | .Both left right => left.val < pc ∧ right.val < pc
    | .Hide _ body => body.val < pc
    | .Call target _ _ => target.val < nodes.val.length
    | _ => True

def groundName (pattern : Nat → Pat) (id : Usize) : GTerm :=
  (pattern id.val).bind fun _ => .sym ""

theorem layout_of_slot_readout (decoded : DecodedPlan) (pattern : Nat → Pat) (symbol : Nat → Sym)
    (terms : Slice RawNode) (nodes : Slice plan.Instruction) (slots : Slice demand.Slots)
    (tape : SourceTape decoded pattern terms nodes) (arena : OrderedArena terms pattern)
    (spellings : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (canonical : GroundIndexes terms symbol)
    (absent : ∀ id, terms.val.length ≤ id → pattern id = .var 0)
    (slotCount : slots.val.length = terms.val.length) (flags : SlotReadout pattern slots.val) :
    Layout decoded (fun id => pattern id.val) (groundName pattern) terms nodes slots := by
  constructor
  · exact tape.instruction
  · intro pc code read
    have bounds := tape.bounds pc code read
    cases code
    case Equation left right => exact ⟨bounds.1, bounds.2, by simpa [slotCount] using bounds⟩
    all_goals exact bounds
  · intro id raw slot found toSlot
    cases raw with
    | Var actual =>
      obtain rfl := Option.some.inj toSlot
      exact arena.variable_at id.val actual found
    | Sym _ => cases toSlot
    | App _ _ => cases toSlot
  · intro id info found classified
    exact constant_of_no_variables _ ((flags id.val info found).2.mp classified) (fun _ => .sym "")
  · intro left right closedL closedR equal
    exact canonical_ground_id terms pattern symbol arena spellings canonical absent
      left right _ _ closedL closedR equal

/-- The actual compiled metadata builder reads its own term-groundness
records, then performs its call-blind and anchored passes. Its output
provides only certified ground keys or a certified empty producer. -/
theorem source_metadata_spec (decoded : DecodedPlan) (pattern : Nat → Pat) (symbol : Nat → Sym)
    (terms : Slice RawNode) (nodes : Slice plan.Instruction)
    (tape : SourceTape decoded pattern terms nodes) (arena : OrderedArena terms pattern)
    (spellings : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (canonical : GroundIndexes terms symbol)
    (absent : ∀ id, terms.val.length ≤ id → pattern id = .var 0) :
    plan.source_metadata terms nodes ⦃ output =>
      (output.1.val.length = terms.val.length ∧ SlotReadout pattern output.1.val) ∧
      FullReadout (KeyCertified decoded (groundName pattern) (fun id => GroundAt (pattern id.val) (groundName pattern id)))
        nodes output.2.val ⦄ := by
  unfold plan.source_metadata
  step with term_slots_spec terms pattern arena as ⟨slots, count, known⟩
  have layout := layout_of_slot_readout decoded pattern symbol terms nodes (Vec.deref slots) tape arena
    spellings canonical absent (by simpa [Vec.deref] using count) (by simpa [Vec.deref] using known)
  step with mandatory_metadata_certified decoded (fun id => pattern id.val) (groundName pattern)
    terms nodes (Vec.deref slots) layout as ⟨out, certified⟩
  exact ⟨count, known, certified⟩

end RwLogVerified.RuntimeMetadata
