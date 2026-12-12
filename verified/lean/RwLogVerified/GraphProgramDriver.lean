import RwLogVerified.GraphExprDriver

/-! The extracted program driver resolves the open graph roots in source declaration order. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph RwLog RwLog.Runtime

namespace RwLogVerified.GraphProgramDriver

open GraphLowering GraphCallFixups GraphSpanDriver GraphExprDriver Optimized

abbrev RawDefs := List (Name × source.Expr)

def decodeDefs (defs : RawDefs) : List (Name × Rel) := defs.map fun (decl, expr) => (decl, decodeExpr expr)

def decodeRoots (roots : Roots) : List (Name × Nat) := roots.map fun (decl, pc) => (decl, pc.val)

def tally (cost : source.Expr → Nat) (defs : RawDefs) : Nat := (defs.map fun row => cost row.2).sum

abbrev nodesOf : RawDefs → Nat := tally requiredNodes
private abbrev definitionArena (body : source.Expr) : Nat := arenaNeeded body + 1

abbrev arenaOf : RawDefs → Nat := tally definitionArena

def ExprFits (expr : source.Expr) : Prop := termsFit expr ∧ 1 + slotDemand expr ≤ Usize.max ∧ work expr + 4 ≤ Usize.max

inductive DefinitionRoots {S : Type} (rep : S → Usize → Pat → Prop) (state : S) (tape : Tape) :
    RawDefs → Roots → Prop where
  | nil : DefinitionRoots rep state tape [] []
  | cons {decl : Name} {body : source.Expr} {address : Usize} {defs : RawDefs} {roots : Roots} :
    OpenAt rep state tape address (compileGraph (decodeExpr body)) → DefinitionRoots rep state tape defs roots →
    DefinitionRoots rep state tape ((decl, body) :: defs) ((decl, address) :: roots)

theorem DefinitionRoots.extend {S : Type} {rep : S → Usize → Pat → Prop} {before after : S}
    {tape more : Tape} {defs : RawDefs} {roots : Roots} (known : DefinitionRoots rep before tape defs roots)
    (arena : Preserves rep before after) (appends : TapeExtends tape more) : DefinitionRoots rep after more defs roots := by
  induction known with
  | nil => exact .nil
  | cons enc _ ih => exact .cons (enc.extend arena appends) ih

theorem DefinitionRoots.snoc {S : Type} {rep : S → Usize → Pat → Prop} {state : S} {tape : Tape}
    {defs : RawDefs} {roots : Roots} (known : DefinitionRoots rep state tape defs roots)
    (decl : Name) (body : source.Expr) (address : Usize) (encoded : OpenAt rep state tape address (compileGraph (decodeExpr body))) :
    DefinitionRoots rep state tape (defs ++ [(decl, body)]) (roots ++ [(decl, address)]) := by
  induction known with
  | nil => exact .cons encoded .nil
  | cons first _ ih => exact .cons first ih

theorem DefinitionRoots.decode {S : Type} {rep : S → Usize → Pat → Prop} {state : S} {tape : Tape}
    {defs : RawDefs} {roots : Roots} {term : Usize → Pat} (known : DefinitionRoots rep state tape defs roots)
    (decode : DecodesTerms rep state term) :
    BodiesAt term tape.nodes.val tape.calls.val (decodeDefs defs) (decodeRoots roots) := by
  induction known with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.encoded term decode) ih

private theorem DefinitionRoots.lookup_within {S : Type} {rep : S → Usize → Pat → Prop} {state : S}
    {tape : Tape} {defs : RawDefs} {roots : Roots} (known : DefinitionRoots rep state tape defs roots) :
    ∀ decl address, roots.lookup decl = some address → address.val < tape.nodes.val.length := by
  induction known with
  | nil => simp
  | @cons decl _ address _ roots first _ ih =>
    intro request found lookup
    cases selected : request == decl with
    | false => exact ih request found (by simpa [List.lookup_cons, selected] using lookup)
    | true =>
      have same : address = found := by simpa [List.lookup_cons, selected] using lookup
      exact same ▸ first.inBounds

private theorem lookup_decoded_roots (roots : Roots) (decl : Name) :
    (decodeRoots roots).lookup decl = (roots.lookup decl).map (fun pc => pc.val) := by
  induction roots with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨spelling, pc⟩ := head
    cases compare : decl == spelling <;> simp [decodeRoots, List.lookup_cons, compare, ← ih]

private theorem take_tally_le (cost : source.Expr → Nat) (defs : RawDefs) (position : Nat) :
    tally cost (defs.take position) ≤ tally cost defs := by
  calc
    tally cost (defs.take position) ≤ tally cost (defs.take position) + tally cost (defs.drop position) := Nat.le_add_right _ _
    _ = tally cost (defs.take position ++ defs.drop position) := by simp [tally]
    _ = tally cost defs := congrArg (tally cost) (List.take_append_drop position defs)

private theorem one_more_tally (cost : source.Expr → Nat) (defs : RawDefs) (i : Nat) (inside : i < defs.length) :
    tally cost (defs.take (i + 1)) = tally cost (defs.take i) + cost defs[i].2 := by
  rw [List.take_succ_eq_append_getElem inside, tally, List.map_append, List.sum_append]
  simp [tally]

private theorem compile_program_loop_spec {S : Type} (adapter : driver.PlanAdapter S)
    (valid : Roots → S → Prop) (rep : S → Usize → Pat → Prop)
    (scope : Roots → source.Span → S → List Usize → Prop) (footprint : S → Nat)
    (correct : CorrectAdapter adapter valid rep scope footprint)
    (state : S) (definitions : Slice (Option (Name × source.Expr))) (defs : RawDefs) (tape : Tape)
    (read : definitions.val = defs.map some) (validState : valid [] state) (validTape : TapeAt tape)
    (eachFits : ∀ pair ∈ defs, ExprFits pair.2)
    (room : tape.nodes.val.length + nodesOf defs ≤ Usize.max)
    (arenaRoom : footprint state + arenaOf defs ≤ Usize.max) :
    driver.compile_program_loop adapter state definitions tape 0#usize ⦃ out =>
      ∃ roots, valid roots out.1 ∧ Preserves rep state out.1 ∧
        footprint out.1 ≤ footprint state + arenaOf defs ∧ TapeAt out.2.2 ∧ TapeExtends tape out.2.2 ∧
        DefinitionRoots rep out.1 out.2.2 defs roots ∧
        out.2.2.nodes.val.length = tape.nodes.val.length + nodesOf defs ⦄ := by
  unfold driver.compile_program_loop
  let Inv : S × Slice (Option (Name × source.Expr)) × Tape × Usize → Prop := fun (sink, raw, current, pos) =>
    ∃ roots, pos.val ≤ defs.length ∧ raw.val.length = defs.length ∧
      (∀ i, pos.val ≤ i → raw.val[i]? = (defs.map some)[i]?) ∧
      valid roots sink ∧ Preserves rep state sink ∧ TapeAt current ∧ TapeExtends tape current ∧
      DefinitionRoots rep sink current (defs.take pos.val) roots ∧
      current.nodes.val.length = tape.nodes.val.length + nodesOf (defs.take pos.val) ∧
      footprint sink ≤ footprint state + arenaOf (defs.take pos.val)
  apply loop.spec_decr_nat (fun st : S × Slice (Option (Name × source.Expr)) × Tape × Usize =>
    defs.length - st.2.2.2.val) Inv
  · rintro ⟨sink, raw, current, position⟩ proof
    obtain ⟨roots, within, len, untouched, dir, arena, safe, tapeExt, already, tapeLen, used⟩ := proof
    unfold driver.compile_program_loop.body
    dsimp only
    split
    · have inside : position.val < raw.val.length := by scalar_tac
      have i : position.val < defs.length := by omega
      step with Slice.index_mut_usize_spec raw position inside as ⟨entry, put, loaded, putSpec⟩
      let record := defs[position.val]
      have entryExact : entry = some record := by
        have same := untouched position.val (Nat.le_refl _)
        rw [List.getElem?_eq_getElem inside, List.getElem?_map, List.getElem?_eq_getElem i] at same
        exact loaded.trans (Option.some.inj same)
      simp only [entryExact, core.option.Option.expect, Result.ofOption, Std.bind_ok]
      rcases unpacked : record with ⟨decl, body⟩
      have exactlyAt : defs[position.val] = (decl, body) := unpacked
      have fit : ExprFits body := by
        have recorded := eachFits record (List.getElem_mem i)
        simpa only [unpacked] using recorded
      obtain ⟨terms, slots, budget⟩ := fit
      have nodeBudget : current.nodes.val.length + requiredNodes body ≤ Usize.max := by
        have enough := take_tally_le requiredNodes defs (position.val + 1)
        rw [one_more_tally requiredNodes defs position.val i] at enough
        rw [exactlyAt] at enough
        change nodesOf (defs.take position.val) + requiredNodes body ≤ nodesOf defs at enough
        omega
      have storageBudget : footprint sink + arenaNeeded body + 1 ≤ Usize.max := by
        have enough := take_tally_le definitionArena defs (position.val + 1)
        rw [one_more_tally definitionArena defs position.val i, exactlyAt] at enough
        change arenaOf (defs.take position.val) + (arenaNeeded body + 1) ≤ arenaOf defs at enough
        omega
      step with compile_expression_spec adapter valid rep scope footprint correct roots sink current body dir safe
        terms slots budget nodeBudget (by omega) as ⟨address, added, expanded, addedValid, addedKeeps, addedSize, expandedAt, tapeStep,
          expandedCount, meaning⟩
      step with correct.insert roots added decl address addedValid (by omega) as ⟨nextSink, nextValid, insertKeeps, finalSize⟩
      step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, cursor⟩
      have sameTape := TapeExtends.refl expanded
      have keep := addedKeeps.trans insertKeeps
      have readRoots := already.extend keep tapeStep
      have newBody := meaning.extend insertKeeps sameTape
      have written : DefinitionRoots rep nextSink expanded (defs.take next.val) (roots ++ [(decl, address)]) := by
        rw [cursor, List.take_succ_eq_append_getElem i, exactlyAt]
        exact readRoots.snoc decl body address newBody
      refine ⟨⟨roots ++ [(decl, address)], by omega, ?_, ?_, nextValid, arena.trans keep,
        expandedAt, tapeExt.trans tapeStep, written, ?_, ?_⟩, by omega⟩
      · simp [putSpec, Slice.set, len]
      · intro j future
        simp only [putSpec, Slice.set_val_eq]
        rw [List.getElem?_set_ne (by omega : position.val ≠ j)]
        exact untouched j (by omega)
      · rw [expandedCount, tapeLen, cursor]
        simp only [nodesOf, one_more_tally requiredNodes defs position.val i, exactlyAt, Nat.add_assoc]
      · rw [cursor]
        have spend := one_more_tally definitionArena defs position.val i
        rw [exactlyAt] at spend
        change arenaOf (defs.take (position.val + 1)) = arenaOf (defs.take position.val) + (arenaNeeded body + 1) at spend
        rw [spend]
        omega
    · have final : position.val = defs.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨roots, dir, arena, by simpa only [final, List.take_length] using used, safe, tapeExt,
        by simpa only [final, List.take_length] using already,
        by simpa only [final, List.take_length] using tapeLen⟩
  · refine ⟨[], by simp, by simp [read], ?_, validState, Preserves.refl rep state, validTape,
      TapeExtends.refl tape, .nil, by simp [tally], by simp [tally]⟩
    intro i _
    rw [read]

/-- Read the emitted Rust tape at its original addresses. The operation only decodes operands. -/
def decodePlan (nodes : Vec Instruction) (root : Usize) (roots : Roots) (term : Usize → Pat)
    (sorts : Sorts) : DecodedPlan where
  nodes := (nodes.val.map (decodeInstruction term)).toArray
  root := root.val
  body := fun decl => ((decodeRoots roots).lookup decl).getD 0
  sorts := sorts

theorem decodePlan_read (nodes : Vec Instruction) (root : Usize) (roots : Roots) (term : Usize → Pat)
    (sorts : Sorts) (pc : Nat) :
    (decodePlan nodes root roots term sorts).nodes[pc]? = (nodes.val[pc]?).map (decodeInstruction term) := by
  simp [decodePlan, List.getElem?_map]

/-- Native tape appends preserve the decoded prefix when the term
readouts of the previously compiled instructions agree. -/
theorem decodePlan_nodes_extend (before after : Vec Instruction) (root : Usize) (roots : Roots)
    (earlier later : Usize → Pat) (sorts : Sorts)
    (kept : before.val <+: after.val)
    (same : ∀ instruction ∈ before.val, decodeInstruction earlier instruction = decodeInstruction later instruction) :
    (decodePlan before root roots earlier sorts).nodes.toList <+:
      (decodePlan after root roots later sorts).nodes.toList := by
  change before.val.map (decodeInstruction earlier) <+: after.val.map (decodeInstruction later)
  have decode : before.val.map (decodeInstruction earlier) = before.val.map (decodeInstruction later) :=
    List.map_congr_left same
  rw [decode]
  exact kept.map _

/-- Source instructions and definition roots remain encoded after a tape
append if the new term readout agrees on the previously issued instructions. -/
theorem decodePlan_extend_readout (before after : Vec Instruction) (root : Usize) (roots : Roots)
    (earlier later : Usize → Pat) (sorts : Sorts) {P : Program} {q : Rel}
    (kept : before.val <+: after.val)
    (same : ∀ instruction ∈ before.val, decodeInstruction earlier instruction = decodeInstruction later instruction)
    (compiled : (decodePlan before root roots earlier sorts).SourceAt P q) :
    (decodePlan after root roots later sorts).SourceAt P q := by
  let original := decodePlan before root roots earlier sorts
  let next := decodePlan after root roots later sorts
  obtain ⟨suffix, appended⟩ := decodePlan_nodes_extend before after root roots earlier later sorts kept same
  change original.nodes.toList ++ suffix = next.nodes.toList at appended
  have preserved (pc : Nat) (instruction : DecodedInstruction)
      (had : original.nodes[pc]? = some instruction) : next.nodes[pc]? = some instruction := by
    have stored : original.nodes.toList[pc]? = some instruction := by simpa using had
    have found : next.nodes.toList[pc]? = some instruction := by
      rw [← appended, List.getElem?_append_left (List.getElem?_eq_some_iff.mp stored).1, stored]
    simpa using found
  have transfer {pc : Nat} {graph : Graph} (encoded : original.Encoded pc graph) :
      next.Encoded pc graph := by
    induction encoded with
    | empty read => exact .empty (preserved _ _ read)
    | unit read => exact .unit (preserved _ _ read)
    | equation read => exact .equation (preserved _ _ read)
    | domain read => exact .domain (preserved _ _ read)
    | call read => exact .call (preserved _ _ read)
    | choice read left right ihLeft ihRight => exact .choice (preserved _ _ read) ihLeft ihRight
    | both read left right ihLeft ihRight => exact .both (preserved _ _ read) ihLeft ihRight
    | hide read inside ih => exact .hide (preserved _ _ read) ih
  exact ⟨compiled.sorts_eq, transfer compiled.root, fun decl => transfer (compiled.bodies decl)⟩

/-- Finite completion layers extend the native tape without changing any
source instruction or definition root. -/
theorem decodePlan_extend (before after : Vec Instruction) (root : Usize) (roots : Roots)
    (term : Usize → Pat) (sorts : Sorts) {P : Program} {q : Rel}
    (kept : before.val <+: after.val) (compiled : (decodePlan before root roots term sorts).SourceAt P q) :
    (decodePlan after root roots term sorts).SourceAt P q :=
  decodePlan_extend_readout before after root roots term term sorts kept (by simp) compiled

private theorem decodes_tape (nodes : Vec Instruction) (root : Usize) (roots : Roots) (term : Usize → Pat)
    (sorts : Sorts) : DecodesTape (decodePlan nodes root roots term sorts) term nodes.val := by
  intro pc instruction read
  simp [decodePlan, List.getElem?_map, read]

/-- The actual Rust compiler control produces `SourceAt` for its emitted tape and query address.
Its externally interpreted fields are the arena's term IDs, ordered source sorts, and the native
adapter invariants for name and term lookups. Join and span metadata do not enter this denotation. -/
theorem compile_program_spec {S : Type} (adapter : driver.PlanAdapter S) (valid : Roots → S → Prop)
    (rep : S → Usize → Pat → Prop) (scope : Roots → source.Span → S → List Usize → Prop)
    (footprint : S → Nat) (correct : CorrectAdapter adapter valid rep scope footprint) (state : S) (definitions : Slice (Option (Name × source.Expr)))
    (defs : RawDefs) (query : source.Expr) (read : definitions.val = defs.map some) (validState : valid [] state)
    (definitionFits : ∀ pair ∈ defs, ExprFits pair.2) (queryFits : ExprFits query)
    (room : 1 + nodesOf defs + requiredNodes query ≤ Usize.max)
    (arenaRoom : footprint state + arenaOf defs + arenaNeeded query ≤ Usize.max) :
    driver.compile_program adapter state definitions query ⦃ out =>
      ∃ roots, valid roots out.2.1 ∧ Preserves rep state out.2.1 ∧
        footprint out.2.1 ≤ footprint state + arenaOf defs + arenaNeeded query ∧
        Postorder out.1.1.val ∧ out.1.1.val[0]? = some .Empty ∧ CallTargetsAt out.1.1.val ∧
        CallOffsetsFit out.1.1.val ∧
        ∀ term, DecodesTerms rep out.2.1 term → ∀ sorts,
          (decodePlan out.1.1 out.1.2 roots term sorts).SourceAt ⟨decodeDefs defs, sorts⟩ (decodeExpr query) ⦄ := by
  obtain ⟨terms, slots, workQuery⟩ := queryFits
  unfold driver.compile_program
  have initialRoom : (Vec.new Instruction).val.length < Usize.max := by
    change 0 < Usize.max
    omega
  step with Vec.push_spec (Vec.new Instruction) .Empty initialRoom as ⟨nodes, initial⟩
  let tape : Tape := ⟨nodes, Vec.new Fixup⟩
  have initialCount : tape.nodes.val.length = 1 := by simp [tape, initial, Vec.new]
  have initialAt : TapeAt tape := by
    refine ⟨?_, ?_, by simp [tape, Vec.new], ?_, ?_, ?_⟩
    · simp [tape, initial, Vec.new]
    · constructor
      · intro i inside
        simp [tape, Vec.new] at inside
      · intro i j inside also same
        simp [tape, Vec.new] at inside
    · have start : Postorder [] := by simp [Postorder]
      exact start.snoc (instruction := .Empty) (by simpa [tape, Vec.new] using initial) trivial
    · intro pc target left right stored
      cases pc <;> simp [tape, Vec.new, initial] at stored
    · intro pc target left right stored
      cases pc <;> simp [tape, Vec.new, initial] at stored
  step with compile_program_loop_spec adapter valid rep scope footprint correct state definitions defs tape
    read validState initialAt definitionFits (by rw [initialCount]; omega) (by omega)
    as ⟨added, _, bodiesTape, roots, knownDirectory, afterDefs, defsSize, bodiesTapeAt, _, rootsOpen, count⟩
  step with compile_expression_spec adapter valid rep scope footprint correct roots added bodiesTape query knownDirectory bodiesTapeAt
    terms slots workQuery (by rw [count, initialCount]; exact room) (by omega)
    as ⟨address, final, complete, validFinal, afterQuery, querySize, completeAt, tapeStep, _, queryOpen⟩
  have bodyOpen := rootsOpen.extend afterQuery tapeStep
  have frame : complete.calls.deref.val = complete.calls.val := by simp [Vec.deref]
  have fixupRecords : FixupsAt complete.calls.deref.val complete.nodes.val := by rw [frame]; exact completeAt.fixups
  step with patch_calls_spec adapter.loweringDefinitionLookupInst final (fun decl => roots.lookup decl)
    (fun decl => correct.lookup roots final decl validFinal) complete.nodes complete.calls.deref fixupRecords
    as ⟨finished, patched, succeeds, patchedAt⟩
  rw [frame] at patchedAt
  step with massert_spec (finished = true) succeeds
  have directoryInBounds (decl : Name) : ((roots.lookup decl).getD 0#usize).val < complete.nodes.val.length := by
    cases exactLookup : roots.lookup decl with
    | none =>
      have emptyInBounds := (List.getElem?_eq_some_iff.mp completeAt.empty).1
      simpa [exactLookup] using emptyInBounds
    | some target => simpa [exactLookup] using bodyOpen.lookup_within decl target exactLookup
  refine ⟨roots, validFinal, afterDefs.trans afterQuery, by omega,
    patchedAt.preserves_postorder completeAt.fixups completeAt.ordered,
    patchedAt.preserves_empty completeAt.fixups completeAt.empty,
    patchedAt.targets_in_bounds completeAt.fixups completeAt.call_sites directoryInBounds,
    patchedAt.preserves_call_offsets completeAt.fixups completeAt.call_offsets_fit, ?_⟩
  intro term known sorts
  have resolvedDirectory (decl : Name) :
      ((roots.lookup decl).getD 0#usize).val = ((decodeRoots roots).lookup decl).getD 0 := by
    rw [lookup_decoded_roots]
    cases roots.lookup decl <;> rfl
  exact source_at_of_resolved ⟨decodeDefs defs, sorts⟩ (decodeExpr query) (decodeRoots roots)
    completeAt.fixups patchedAt (decodes_tape patched address roots term sorts) rfl resolvedDirectory rfl
    completeAt.empty (queryOpen.encoded term known) (bodyOpen.decode known)

end RwLogVerified.GraphProgramDriver
