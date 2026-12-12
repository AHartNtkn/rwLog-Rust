import RwLogVerified.Images

open Aeneas Aeneas.Std Result

namespace RwLogVerified.SourceCertificate

theorem spelling_read {spelling : String} {bytes : Slice U8}
    (read : alloc.string.String.as_bytes spelling = .ok bytes) : bytes.val = spellingBytes spelling := by
  unfold alloc.string.String.as_bytes at read
  split at read
  · cases Result.ok_injective read
    exact Slice.from_val _ _
  · simp at read

theorem spelling_bytes_injective : Function.Injective spellingBytes := by
  intro left right equal
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have restored := congrArg (List.map (fun byte : U8 => UInt8.ofBitVec byte.bv)) equal
  simp [spellingBytes, List.map_map, Function.comp_def] at restored
  exact congrArg Array.toList restored

/-- A successful checked spelling is the exact raw String at the claimed ID. -/
theorem spelled_at {symbols : Slice String} {id : Usize} {raw : String}
    (accepted : rwlog_certificate.source.spelled symbols id raw = .ok true) :
    symbols.val[id.val]? = some raw := by
  unfold rwlog_certificate.source.spelled at accepted
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice String) symbols id =
      .ok symbols.val[id.val]? := rfl
  rw [read, Std.bind_ok] at accepted
  cases storedAt : symbols.val[id.val]? with
  | none => rw [storedAt] at accepted; simp at accepted
  | some stored =>
    rw [storedAt] at accepted
    by_cases rawFits : (spellingBytes raw).length ≤ Usize.max
    · by_cases storedFits : (spellingBytes stored).length ≤ Usize.max
      · simp only [alloc.string.String.as_bytes, rawFits, storedFits, dite_eq_left, Std.bind_ok] at accepted
        have exactCompare := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
          (Slice.from (spellingBytes raw) rawFits) (Slice.from (spellingBytes stored) storedFits)
          (by intro x y; simp [WP.spec_ok])
        rw [accepted, WP.spec_ok] at exactCompare
        have same := congrArg Slice.val (exactCompare.mp rfl)
        have sameSpelling := spelling_bytes_injective (by simpa using same)
        rw [sameSpelling]
      · simp [alloc.string.String.as_bytes, rawFits, storedFits] at accepted
    · simp [alloc.string.String.as_bytes, rawFits] at accepted

open rwlog_certificate

abbrev Node := rwlog_certificate.rwlog_term.view.Node
abbrev TermRecord := U8 × Usize × Usize

/-- The shared wire shape keeps the original input variable number. -/
def termRecord : Node → TermRecord
  | .Var slot => (0#u8, slot, 0#usize)
  | .Sym symbol => (1#u8, symbol, 0#usize)
  | .App fn arg => (2#u8, fn, arg)

def RecordsBetween (nodes : Slice Node) (records : Slice TermRecord) (first stop : Nat) : Prop :=
  ∀ i, first ≤ i → i < stop →
    ∃ node, nodes.val[i]? = some node ∧ records.val[i]? = some (termRecord node)

private theorem source_term_matcher (node : Node) (record : TermRecord) :
    source_term_record_matches node record ⦃ accepted => accepted = true ↔ record = termRecord node ⦄ := by
  obtain ⟨tag, first, second⟩ := record
  cases node <;>
    simp [source_term_record_matches, termRecord] <;> repeat' split <;> simp_all [WP.spec_ok]

private theorem source_term_record_loop (nodes : Slice Node) (records : Slice TermRecord)
    (lengths : records.val.length ≤ nodes.val.length) (initial : Usize) (inside : initial.val ≤ records.val.length) :
    check_source_term_records_loop nodes records initial ⦃ accepted =>
      accepted = true ↔ RecordsBetween nodes records initial.val records.val.length ⦄ := by
  unfold check_source_term_records_loop
  apply loop.spec_decr_nat (fun i : Usize => records.val.length - i.val)
    (fun i => initial.val ≤ i.val ∧ i.val ≤ records.val.length ∧
      RecordsBetween nodes records initial.val i.val)
  · intro i ⟨begins, atMost, scanned⟩
    unfold check_source_term_records_loop.body
    dsimp only
    split
    · have atRecord : i.val < records.val.length := by scalar_tac
      have atNode : i.val < nodes.val.length := by omega
      step with Slice.index_usize_spec nodes i atNode as ⟨node, selectedNode⟩
      step with Slice.index_usize_spec records i atRecord as ⟨record, selectedRecord⟩
      have nodeAt : nodes.val[i.val]? = some node := by simp [selectedNode]
      have recordAt : records.val[i.val]? = some record := by simp [selectedRecord]
      refine WP.spec_bind (source_term_matcher node record) fun valid matched => ?_
      cases valid with
      | false =>
        have rejected : ¬ RecordsBetween nodes records initial.val records.val.length := by
          intro anyway
          obtain ⟨prior, found, same⟩ := anyway i.val begins atRecord
          have earlier := Option.some.inj (nodeAt.symm.trans found)
          subst prior
          exact Bool.false_ne_true (matched.mpr (Option.some.inj (recordAt.symm.trans same)))
        exact (WP.spec_ok _).mpr (by simp [rejected])
      | true =>
        simp only [ite_true]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, nextVal⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro j lo hi
        by_cases earlier : j < i.val
        · exact scanned j lo earlier
        · have equal : j = i.val := by omega
          subst j
          exact ⟨node, nodeAt, recordAt.trans (congrArg some (matched.mp rfl))⟩
    · have atEnd : i.val = records.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using scanned)
  · exact ⟨le_rfl, inside, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

/-- Every checked source slot has the identical raw-slot record in the witness
arena prefix. Dense span slots use a separate renaming witness. -/
theorem check_source_term_records_spec (nodes : Slice Node) (records : Slice TermRecord) :
    check_source_term_records nodes records ⦃ accepted => accepted = true ↔
      records.val.length ≤ nodes.val.length ∧ RecordsBetween nodes records 0 records.val.length ⦄ := by
  unfold check_source_term_records
  dsimp only
  split
  · have impossible : ¬ records.val.length ≤ nodes.val.length := by scalar_tac
    simp [WP.spec_ok, impossible]
  · have lengths : records.val.length ≤ nodes.val.length := by scalar_tac
    simpa only [lengths, true_and, show (0#usize).val = 0 from rfl] using
      source_term_record_loop nodes records lengths 0#usize (Nat.zero_le _)

abbrev RawTerm := rwlog_graph.source.SourceTerm
abbrev RawSpan := rwlog_graph.source.Span
abbrev RawExpr := rwlog_graph.source.Expr
abbrev RawProgram := rwlog_graph.source.SourceProgram

/-- A raw input term occupies a tape position. Application links point
backward, and variables retain the exact raw ID from the typed input. -/
inductive TermAt (symbols : Slice String) (records : Slice TermRecord) :
    Usize → RawTerm → Prop
  | var {atId slot} (record : records.val[atId.val]? = some (0#u8, slot, 0#usize)) :
      TermAt symbols records atId (.Var slot)
  | sym {atId id spelling}
      (record : records.val[atId.val]? = some (1#u8, id, 0#usize))
      (spelled : symbols.val[id.val]? = some spelling) :
      TermAt symbols records atId (.Sym spelling)
  | app {atId left right fn arg}
      (record : records.val[atId.val]? = some (2#u8, left, right))
      (leftBefore : left < atId) (rightBefore : right < atId)
      (function : TermAt symbols records left fn) (argument : TermAt symbols records right arg) :
      TermAt symbols records atId (.App fn arg)

private theorem termRecord_injective : Function.Injective termRecord := by
  intro left right equal
  cases left <;> cases right <;> simp [termRecord] at equal ⊢ <;> simp_all

private theorem node_read {nodes : Slice Node} {records : Slice TermRecord}
    (checked : RecordsBetween nodes records 0 records.val.length)
    {id : Usize} {node : Node} (record : records.val[id.val]? = some (termRecord node)) :
    nodes.val[id.val]? = some node := by
  have inside := (List.getElem?_eq_some_iff.mp record).choose
  obtain ⟨actual, observed, stored⟩ := checked id.val (Nat.zero_le _) inside
  have same := termRecord_injective (Option.some.inj (stored.symm.trans record))
  exact same ▸ observed

/-- Interpret the exact typed input with its original variable numbering. -/
def rawPattern : RawTerm → RwLog.Pat
  | .Var raw => .var raw.val
  | .Sym spelling => .sym spelling
  | .App fn arg => .app (rawPattern fn) (rawPattern arg)

/-- A checked source term denotes the same pattern in the checked raw witness
prefix. This uses the original variable numbering. -/
theorem TermAt.interpret {symbols : Slice String} {records : Slice TermRecord} {nodes : Slice Node}
    {spell : Usize → RwLog.Sym} {terms : Usize → RwLog.Pat} {position : Usize} {input : RawTerm}
    (matched : TermAt symbols records position input)
    (checked : RecordsBetween nodes records 0 records.val.length)
    (meaning : Images.ArenaAt nodes spell terms)
    (names : ∀ id raw, symbols.val[id.val]? = some raw → spell id = raw) :
    terms position = rawPattern input := by
  induction matched with
  | var record => exact meaning.var (node_read checked (node := .Var _) record)
  | sym record nameAt =>
    rw [meaning.sym (node_read checked (node := .Sym _) record), names _ _ nameAt]
    rfl
  | app record _ _ _ _ function argument =>
    rw [meaning.app (node_read checked (node := .App _ _) record), function, argument]
    rfl

theorem returnedBind {α β : Type} {m : Result α} {k : α → Result β} {output : β}
    (returned : Std.bind m k = .ok output) :
    ∃ value, m = .ok value ∧ k value = .ok output := by
  induction m using Result.cases with
  | ret value => exact ⟨value, rfl, by simpa only [Std.bind_ok] using returned⟩
  | vis effect resume => simp [Std.bind_vis] at returned
  | div => simp [Std.bind_div] at returned

private def LoopEvidence {State : Type} (rank : State → Nat) (holds : State → Prop)
    (state : State) : ControlFlow State Bool → Prop
  | .done answer => answer = true → holds state
  | .cont next => rank next < rank state ∧ (holds next → holds state)

private theorem acceptedLoop {State : Type} (body : State → Result (ControlFlow State Bool))
    (rank : State → Nat) (holds : State → Prop)
    (transfer : ∀ state result, body state = .ok result → LoopEvidence rank holds state result)
    {state : State} (accepted : loop body state = .ok true) : holds state := by
  suffices ∀ size state, rank state = size → loop body state = .ok true → holds state
    from this (rank state) state rfl accepted
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro state ranked accepted
    rw [loop.eq_1] at accepted
    obtain ⟨outcome, receipt, finish⟩ := returnedBind accepted
    have transferred := transfer state outcome receipt
    cases outcome with
    | done valid => exact transferred (Result.ok_injective finish)
    | cont next =>
      have ⟨decreases, lift⟩ := transferred
      exact lift (ih (rank next) (by omega) next rfl finish)

private theorem getOptional {α : Type} (slice : Slice α) (id : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) slice id =
      .ok slice.val[id.val]? := rfl

private def pendingWeight {T : Type} [SizeOf T] : (p : Option (source.Pending T)) → Nat
  | none => 0
  | some (.mk input _ next) => sizeOf input + pendingWeight next
termination_by p => sizeOf p

private def PendingAt {T : Type} (represents : Usize → T → Prop) :
    (p : Option (source.Pending T)) → Prop
  | none => True
  | some (.mk input atId next) => represents atId input ∧ PendingAt represents next
termination_by p => sizeOf p

private abbrev Worklist (T : Type) := Option (source.Pending T) × Bool

private def WorklistAt {T : Type} (represents : Usize → T → Prop) (state : Worklist T) : Prop :=
  state.2 = true ∧ PendingAt represents state.1

private theorem termLoopStep (symbols : Slice String) (records : Slice TermRecord)
    (current : Worklist RawTerm) (outcome : ControlFlow (Worklist RawTerm) Bool)
    (returned : source.shape_term_loop.body symbols records current.1 current.2 =
      .ok outcome) :
    LoopEvidence (fun state => pendingWeight state.1) (WorklistAt (TermAt symbols records))
      current outcome := by
  obtain ⟨pending, valid⟩ := current
  cases pending with
  | none =>
    have same : .done valid = outcome := Result.ok_injective returned
    subst outcome
    exact fun success => ⟨success, (PendingAt.eq_1 _).mpr trivial⟩
  | some pending =>
    obtain ⟨input, position, rest⟩ := pending
    simp only [source.shape_term_loop.body, source.Pending.position, source.Pending.input,
      source.Pending.next, getOptional, Std.bind_ok] at returned
    have popDecreases : pendingWeight rest < pendingWeight (some (.mk input position rest)) := by
      rw [pendingWeight]
      cases input <;>
        simp only [rwlog_graph.source.SourceTerm.Var.sizeOf_spec,
          rwlog_graph.source.SourceTerm.Sym.sizeOf_spec,
          rwlog_graph.source.SourceTerm.App.sizeOf_spec] <;> omega
    by_cases checking : valid = true
    · rw [ite_eq_left checking] at returned
      cases selected : records.val[position.val]? with
      | none =>
        rw [selected] at returned
        cases Result.ok_injective returned
        exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
      | some record =>
        obtain ⟨tag, first, second⟩ := record
        rw [selected] at returned
        dsimp only [Prod.casesOn] at returned
        cases input with
        | Var raw =>
          change (if tag = 0#u8 then
            if first = raw then Result.ok (ControlFlow.cont (rest, decide (second = 0#usize)))
            else Result.ok (ControlFlow.cont (rest, false)) else Result.ok (ControlFlow.cont (rest, false))) = .ok outcome at returned
          split at returned
          · rename_i tagged
            split at returned
            · rename_i reads
              cases Result.ok_injective returned
              refine ⟨popDecreases, ?_⟩
              rintro ⟨zero, validRest⟩
              have equality : second = 0#usize := of_decide_eq_true zero
              exact ⟨checking, (PendingAt.eq_2 _ _ _ _).mpr
                ⟨.var (by simpa [tagged, reads, equality] using selected), validRest⟩⟩
            · cases Result.ok_injective returned
              exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
          · cases Result.ok_injective returned
            exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
        | Sym raw =>
          change (if tag = 1#u8 then
            if second = 0#usize then Std.bind (source.spelled symbols first raw)
              (fun accepted => .ok (.cont (rest, accepted)))
            else .ok (.cont (rest, false)) else .ok (.cont (rest, false))) = .ok outcome at returned
          split at returned
          · rename_i tagged
            split at returned
            · rename_i zero
              obtain ⟨matched, spelling, finish⟩ := returnedBind returned
              cases Result.ok_injective finish
              refine ⟨popDecreases, ?_⟩
              rintro ⟨success, validRest⟩
              change matched = true at success
              exact ⟨checking, (PendingAt.eq_2 _ _ _ _).mpr
                ⟨.sym (by simpa [tagged, zero] using selected) (spelled_at (success ▸ spelling)),
                  validRest⟩⟩
            · cases Result.ok_injective returned
              exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
          · cases Result.ok_injective returned
            exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
        | App fn arg =>
          change (if tag = 2#u8 then if first < position then if second < position then
            Std.bind (source.visit arg second rest) (fun latter =>
              Std.bind (source.visit fn first (some latter)) (fun former =>
                .ok (.cont (some former, true))))
            else .ok (.cont (rest, false)) else .ok (.cont (rest, false))
            else .ok (.cont (rest, false))) = .ok outcome at returned
          split at returned
          · rename_i tagged
            split at returned
            · rename_i earlierLeft
              split at returned
              · rename_i earlierRight
                simp only [source.visit, source.Pending.input, source.Pending.position,
                  source.Pending.next, Std.bind_ok] at returned
                cases Result.ok_injective returned
                refine ⟨?_, ?_⟩
                · change pendingWeight (some (.mk fn first (some (.mk arg second rest)))) <
                    pendingWeight (some (.mk (.App fn arg) position rest))
                  simp only [pendingWeight, rwlog_graph.source.SourceTerm.App.sizeOf_spec]
                  omega
                · rintro ⟨_, visited⟩
                  simp only [PendingAt] at visited
                  exact ⟨checking, (PendingAt.eq_2 _ _ _ _).mpr
                    ⟨.app (by simpa [tagged] using selected) earlierLeft earlierRight
                      visited.1 visited.2.1, visited.2.2⟩⟩
              · cases Result.ok_injective returned
                exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
            · cases Result.ok_injective returned
              exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
          · cases Result.ok_injective returned
            exact ⟨popDecreases, fun failed => by simp [WorklistAt] at failed⟩
    · rw [ite_eq_right checking] at returned
      cases Result.ok_injective returned
      exact ⟨popDecreases, fun future => (checking future.1).elim⟩

theorem shape_term_sound {tape : source.SourceTape} {input : RawTerm} {atId : Usize}
    (accepted : source.shape_term tape input atId = .ok true) :
    TermAt tape.symbols tape.terms atId input := by
  have run : loop (fun state => source.shape_term_loop.body tape.symbols tape.terms state.1 state.2)
      (some (.mk input atId none), true) = .ok true := by
    simpa only [source.shape_term, source.visit, source.Pending.input, source.Pending.position,
      source.Pending.next, Std.bind_ok, source.shape_term_loop] using accepted
  have exactPending := acceptedLoop
    (fun state => source.shape_term_loop.body tape.symbols tape.terms state.1 state.2)
    (fun state => pendingWeight state.1)
    (WorklistAt (TermAt tape.symbols tape.terms))
    (termLoopStep tape.symbols tape.terms) run
  simpa [WorklistAt, PendingAt] using exactPending

private theorem useSpec {α : Type} {m : Result α} {value : α} {post : α → Prop}
    (spec : m ⦃ observed => post observed ⦄) (returned : m = .ok value) : post value := by
  simpa only [returned, WP.spec_ok] using spec

private theorem useSliceIndex {α : Type} {slice : Slice α} {i : Usize} {value : α}
    (inside : i.val < slice.val.length)
    (returned : Slice.index_usize slice i = .ok value) : slice.val[i.val]? = some value := by
  have exactValue := useSpec (Slice.index_usize_spec slice i inside) returned
  rw [List.getElem?_eq_getElem inside, exactValue]

private theorem useVecIndex {α : Type} {vector : alloc.vec.Vec α} {i : Usize} {value : α}
    (inside : i.val < vector.val.length)
    (returned : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) vector i = .ok value) :
    vector.val[i.val]? = some value := by
  change alloc.vec.Vec.index_usize vector i = .ok value at returned
  have exactValue := useSpec (alloc.vec.Vec.index_usize_spec vector i inside) returned
  rw [List.getElem?_eq_getElem inside, exactValue]

/-- Bounds and exact length of a contiguous claim within a flat tape. -/
def WindowAt (window : source.Window) (length limit : Nat) : Prop :=
  window.first.val ≤ window.end.val ∧ window.end.val ≤ limit ∧
    window.end.val - window.first.val = length

private theorem covers_sound {window : source.Window} {count limit : Usize}
    (accepted : source.covers window count limit = .ok true) :
    WindowAt window count.val limit.val := by
  unfold source.covers at accepted
  split at accepted
  · rename_i ordered
    split at accepted
    · rename_i bounded
      obtain ⟨span, subtracted, finished⟩ := returnedBind accepted
      have spanLength := (useSpec (Usize.sub_spec ordered) subtracted).1
      have exactLength := of_decide_eq_true (Result.ok_injective finished)
      exact ⟨ordered, bounded, by simpa only [exactLength] using spanLength.symm⟩
    · simp at accepted
  · simp at accepted

private def GuardsAt (tape : source.SourceTape) (guards : source.Window)
    (raw : alloc.vec.Vec RawTerm) (start : Nat) : Prop :=
  ∀ j guard, start ≤ j → raw.val[j]? = some guard →
    ∃ term, tape.guards.val[guards.first.val + j]? = some term ∧
      TermAt tape.symbols tape.terms term guard

/-- A span matches both endpoints and each guard in the original order. -/
structure SpanAt (tape : source.SourceTape) (input : RawSpan) (left right : Usize)
    (guards : source.Window) : Prop where
  lhs : TermAt tape.symbols tape.terms left input.l
  rhs : TermAt tape.symbols tape.terms right input.r
  window : WindowAt guards input.c.val.length tape.guards.val.length
  terms : GuardsAt tape guards input.c 0

private theorem spanLoopStep (tape : source.SourceTape) (raw : alloc.vec.Vec RawTerm)
    (guards : source.Window) (covers : WindowAt guards raw.val.length tape.guards.val.length)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : source.shape_span_loop.body tape.symbols tape.sorted_symbols tape.terms
      tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root raw guards state.1 state.2 = .ok outcome) :
    LoopEvidence (fun state => raw.val.length - state.1.val)
      (fun state => state.2 = true ∧ GuardsAt tape guards raw state.1.val) state outcome := by
  obtain ⟨cursor, valid⟩ := state
  simp only [source.shape_span_loop.body] at returned
  split at returned
  · rename_i checking
    split at returned
    · rename_i inside
      have cursorBound : cursor.val < raw.val.length := by scalar_tac
      obtain ⟨guard, guardCall, afterGuard⟩ := returnedBind returned
      obtain ⟨pos, addCall, afterAdd⟩ := returnedBind afterGuard
      obtain ⟨term, termCall, afterTerm⟩ := returnedBind afterAdd
      obtain ⟨matched, shapeCall, afterShape⟩ := returnedBind afterTerm
      obtain ⟨next, nextCall, finish⟩ := returnedBind afterShape
      cases Result.ok_injective finish
      have posFits : guards.first.val + cursor.val ≤ Usize.max := by
        have max : guards.end.val ≤ Usize.max := by scalar_tac
        rcases covers with ⟨ordered, _, length⟩
        omega
      have position := useSpec (Usize.add_spec (x := guards.first) (y := cursor) posFits) addCall
      have inTape : pos.val < tape.guards.val.length := by
        rcases covers with ⟨_, bound, length⟩
        omega
      have nextFits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have nextValue := useSpec (Usize.add_spec (x := cursor) (y := 1#usize) nextFits) nextCall
      change next.val = cursor.val + 1 at nextValue
      refine ⟨by dsimp; omega, ?_⟩
      intro ⟨success, remainder⟩
      change matched = true at success
      refine ⟨checking, ?_⟩
      intro j input here read
      change cursor.val ≤ j at here
      by_cases later : next.val ≤ j
      · exact remainder j input later read
      · have same : j = cursor.val := by omega
        subst j
        have guardAt := useVecIndex cursorBound guardCall
        have sameGuard := Option.some.inj (guardAt.symm.trans read)
        subst input
        have termAt := useSliceIndex inTape termCall
        rw [position] at termAt
        exact ⟨term, termAt, shape_term_sound (success ▸ shapeCall)⟩
    · rename_i finished
      cases Result.ok_injective returned
      refine fun success => ⟨success, ?_⟩
      intro j input lower read
      change cursor.val ≤ j at lower
      have inside : j < raw.val.length := (List.getElem?_eq_some_iff.mp read).choose
      have : raw.val.length ≤ cursor.val := by scalar_tac
      exact (by omega : False).elim
  · rename_i rejected
    cases Result.ok_injective returned
    exact fun success => (rejected success).elim

theorem shape_span_sound {tape : source.SourceTape} {input : RawSpan}
    {left right : Usize} {guards : source.Window}
    (accepted : source.shape_span tape input left right guards = .ok true) :
    SpanAt tape input left right guards := by
  unfold source.shape_span at accepted
  obtain ⟨cover, coverCall, checked⟩ := returnedBind accepted
  split at checked
  · cases cover
    · contradiction
    have window := covers_sound coverCall
    obtain ⟨lhs, leftCall, afterLeft⟩ := returnedBind checked
    cases lhs
    · simp at afterLeft
    simp only [ite_true] at afterLeft
    obtain ⟨rhs, rightCall, afterRight⟩ := returnedBind afterLeft
    cases rhs
    · simp at afterRight
    simp only [ite_true] at afterRight
    have run : loop (fun state => source.shape_span_loop.body tape.symbols tape.sorted_symbols tape.terms
        tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
        tape.sort_names tape.sorts tape.cases tape.arguments
        tape.exclusions tape.root input.c guards state.1 state.2) (0#usize, true) = .ok true := afterRight
    have inOrder := acceptedLoop _ (fun state => input.c.val.length - state.1.val)
      (fun state => state.2 = true ∧ GuardsAt tape guards input.c state.1.val)
      (spanLoopStep tape input.c guards
        (by simpa only [alloc.vec.Vec.len_val, Slice.len_val] using window)) run
    exact ⟨shape_term_sound leftCall, shape_term_sound rightCall,
      by simpa only [alloc.vec.Vec.len_val, Slice.len_val] using window, inOrder.2⟩
  · simp at checked

/-- The tape instruction at this position decodes to the typed expression.
Calls retain an exact checked declaration position without following it
recursively through the source AST. -/
inductive ExprAt (tape : source.SourceTape) : Usize → RawExpr → Prop
  | zero {position} (record : tape.expressions.val[position.val]? = some .Zero) :
      ExprAt tape position .Zero
  | span {position input left right guards}
      (record : tape.expressions.val[position.val]? = some (.Span left right guards))
      (matched : SpanAt tape input left right guards) : ExprAt tape position (.Span input)
  | or {position left right lhs rhs}
      (record : tape.expressions.val[position.val]? = some (.Or left right))
      (leftBefore : left < position) (rightBefore : right < position)
      (leftAt : ExprAt tape left lhs) (rightAt : ExprAt tape right rhs) :
      ExprAt tape position (.Or lhs rhs)
  | and {position left right lhs rhs}
      (record : tape.expressions.val[position.val]? = some (.And left right))
      (leftBefore : left < position) (rightBefore : right < position)
      (leftAt : ExprAt tape left lhs) (rightAt : ExprAt tape right rhs) :
      ExprAt tape position (.And lhs rhs)
  | seq {position left right lhs rhs}
      (record : tape.expressions.val[position.val]? = some (.Seq left right))
      (leftBefore : left < position) (rightBefore : right < position)
      (leftAt : ExprAt tape left lhs) (rightAt : ExprAt tape right rhs) :
      ExprAt tape position (.Seq lhs rhs)
  | conv {position body input}
      (record : tape.expressions.val[position.val]? = some (.Conv body))
      (before : body < position) (bodyAt : ExprAt tape body input) :
      ExprAt tape position (.Conv input)
  | call {position definition symbol spelling}
      (record : tape.expressions.val[position.val]? = some (.Call definition))
      (named : tape.definitions.names.val[definition.val]? = some symbol)
      (spelled : tape.symbols.val[symbol.val]? = some spelling) :
      ExprAt tape position (.Call spelling)

private theorem exprLoopStep (tape : source.SourceTape) (state : Worklist RawExpr)
    (outcome : ControlFlow (Worklist RawExpr) Bool)
    (returned : source.shape_expr_loop.body tape.symbols tape.sorted_symbols tape.terms
      tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2 = .ok outcome) :
    LoopEvidence (fun state => pendingWeight state.1) (WorklistAt (ExprAt tape)) state outcome := by
  obtain ⟨pending, valid⟩ := state
  cases pending with
  | none =>
    have same : .done valid = outcome := Result.ok_injective returned
    subst outcome
    exact fun success => ⟨success, (PendingAt.eq_1 _).mpr trivial⟩
  | some pending =>
    obtain ⟨input, position, rest⟩ := pending
    simp only [source.shape_expr_loop.body, source.Pending.position, source.Pending.input,
      source.Pending.next, getOptional, Std.bind_ok] at returned
    have pop (accepted : Bool) (matched : accepted = true → valid = true ∧ ExprAt tape position input) :
        LoopEvidence (fun state => pendingWeight state.1) (WorklistAt (ExprAt tape))
          (some (.mk input position rest), valid) (.cont (rest, accepted)) := by
      refine ⟨?_, ?_⟩
      · change pendingWeight rest < pendingWeight (some (.mk input position rest))
        rw [pendingWeight]
        cases input <;> simp only [rwlog_graph.source.Expr.Zero.sizeOf_spec,
          rwlog_graph.source.Expr.Span.sizeOf_spec, rwlog_graph.source.Expr.Or.sizeOf_spec,
          rwlog_graph.source.Expr.And.sizeOf_spec, rwlog_graph.source.Expr.Seq.sizeOf_spec,
          rwlog_graph.source.Expr.Conv.sizeOf_spec, rwlog_graph.source.Expr.Call.sizeOf_spec] <;> omega
      · rintro ⟨success, retained⟩
        exact ⟨(matched success).1, (PendingAt.eq_2 _ _ _ _).mpr ⟨(matched success).2, retained⟩⟩
    have refuse :
        LoopEvidence (fun state => pendingWeight state.1) (WorklistAt (ExprAt tape))
          (some (.mk input position rest), valid) (.cont (rest, false)) :=
      pop false (fun rejected => (Bool.false_ne_true rejected).elim)
    by_cases checking : valid = true
    · rw [ite_eq_left checking] at returned
      cases selected : tape.expressions.val[position.val]? with
      | none =>
        rw [selected] at returned
        cases Result.ok_injective returned
        exact refuse
      | some record =>
        rw [selected] at returned
        have pair (lhs rhs : RawExpr) (left right : Usize)
            (nodes : sizeOf input = 1 + sizeOf lhs + sizeOf rhs)
            (assemble : left < position → right < position →
              ExprAt tape left lhs → ExprAt tape right rhs → ExprAt tape position input)
            (run : (if left < position then if right < position then
              Std.bind (source.visit rhs right rest) (fun latter =>
                Std.bind (source.visit lhs left (some latter)) (fun former =>
                  .ok (.cont (some former, true))))
              else .ok (.cont (rest, false)) else .ok (.cont (rest, false))) = .ok outcome) :
            LoopEvidence (fun state => pendingWeight state.1) (WorklistAt (ExprAt tape))
              (some (.mk input position rest), valid) outcome := by
          split at run
          · rename_i leftBefore
            split at run
            · rename_i rightBefore
              simp only [source.visit, source.Pending.input, source.Pending.position,
                source.Pending.next, Std.bind_ok] at run
              cases Result.ok_injective run
              refine ⟨?_, ?_⟩
              · change pendingWeight (some (.mk lhs left (some (.mk rhs right rest)))) <
                  pendingWeight (some (.mk input position rest))
                simp only [pendingWeight, nodes]
                omega
              · rintro ⟨_, visited⟩
                simp only [PendingAt] at visited
                exact ⟨checking, (PendingAt.eq_2 _ _ _ _).mpr
                  ⟨assemble leftBefore rightBefore visited.1 visited.2.1, visited.2.2⟩⟩
            · cases Result.ok_injective run
              exact refuse
          · cases Result.ok_injective run
            exact refuse
        cases input <;> cases record
        all_goals try (cases Result.ok_injective returned; exact refuse)
        · cases Result.ok_injective returned
          exact pop true (fun _ => ⟨checking, .zero selected⟩)
        · rename_i input left right guards
          obtain ⟨matched, spanCall, finish⟩ := returnedBind returned
          cases Result.ok_injective finish
          exact pop matched (fun accepted => ⟨checking, .span selected (shape_span_sound (accepted ▸ spanCall))⟩)
        · rename_i lhs rhs left right
          exact pair lhs rhs left right (rwlog_graph.source.Expr.Or.sizeOf_spec lhs rhs) (.or selected) returned
        · rename_i lhs rhs left right
          exact pair lhs rhs left right (rwlog_graph.source.Expr.And.sizeOf_spec lhs rhs) (.and selected) returned
        · rename_i lhs rhs left right
          exact pair lhs rhs left right (rwlog_graph.source.Expr.Seq.sizeOf_spec lhs rhs) (.seq selected) returned
        · rename_i input body
          change (if body < position then Std.bind (source.visit input body rest) (fun visited =>
            .ok (.cont (some visited, true))) else .ok (.cont (rest, false))) = .ok outcome at returned
          split at returned
          · rename_i before
            simp only [source.visit, source.Pending.input, source.Pending.position,
              source.Pending.next, Std.bind_ok] at returned
            cases Result.ok_injective returned
            refine ⟨?_, ?_⟩
            · change pendingWeight (some (.mk input body rest)) <
                pendingWeight (some (.mk (.Conv input) position rest))
              simp only [pendingWeight, rwlog_graph.source.Expr.Conv.sizeOf_spec]
              omega
            · rintro ⟨_, visited⟩
              simp only [PendingAt] at visited
              exact ⟨checking, (PendingAt.eq_2 _ _ _ _).mpr ⟨.conv selected before visited.1, visited.2⟩⟩
          · cases Result.ok_injective returned
            exact refuse
        · rename_i raw definition
          change (match tape.definitions.names.val[definition.val]? with
            | none => Result.ok (ControlFlow.cont (rest, false))
            | some symbol => Std.bind (source.spelled tape.symbols symbol raw)
                (fun accepted => Result.ok (ControlFlow.cont (rest, accepted)))) =
              .ok outcome at returned
          cases nameAt : tape.definitions.names.val[definition.val]? with
          | none =>
            rw [nameAt] at returned
            cases Result.ok_injective returned
            exact refuse
          | some symbol =>
            simp only [nameAt] at returned
            obtain ⟨matched, spellingCall, finish⟩ := returnedBind returned
            cases Result.ok_injective finish
            exact pop matched (fun accepted =>
              ⟨checking, .call selected nameAt (spelled_at (accepted ▸ spellingCall))⟩)
    · rw [ite_eq_right checking] at returned
      cases Result.ok_injective returned
      exact pop valid (fun success => (checking success).elim)

theorem shape_expr_sound {tape : source.SourceTape} {input : RawExpr} {position : Usize}
    (accepted : source.shape_expr tape input position = .ok true) : ExprAt tape position input := by
  have run : loop (fun state => source.shape_expr_loop.body tape.symbols tape.sorted_symbols tape.terms
      tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2) (some (.mk input position none), true) = .ok true := by
    simpa only [source.shape_expr, source.visit, source.Pending.input, source.Pending.position,
      source.Pending.next, Std.bind_ok, source.shape_expr_loop] using accepted
  have exactPending := acceptedLoop _ (fun state => pendingWeight state.1) (WorklistAt (ExprAt tape))
    (exprLoopStep tape) run
  simpa [WorklistAt, PendingAt] using exactPending

/-- The tape retains both the spelling and exact body of a typed declaration. -/
def DefinitionAt (tape : source.SourceTape) (position : Nat) (spelling : String) (body : RawExpr) : Prop :=
  ∃ symbol entry, tape.definitions.names.val[position]? = some symbol ∧
    tape.symbols.val[symbol.val]? = some spelling ∧ tape.bodies.val[position]? = some entry ∧
    ExprAt tape entry body

private def DefinitionsFrom (program : RawProgram) (tape : source.SourceTape) (first : Nat) : Prop :=
  ∀ j spelling body, first ≤ j → program.defs.val[j]? = some (spelling, body) →
    DefinitionAt tape j spelling body

private theorem defsLoopStep (program : RawProgram) (tape : source.SourceTape)
    (names : tape.definitions.names.val.length = program.defs.val.length)
    (bodies : tape.bodies.val.length = program.defs.val.length)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : source.shape_defs_loop.body program tape.symbols tape.sorted_symbols tape.terms
      tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2 = .ok outcome) :
    LoopEvidence (fun state => program.defs.val.length - state.1.val)
      (fun state => state.2 = true ∧ DefinitionsFrom program tape state.1.val) state outcome := by
  obtain ⟨cursor, valid⟩ := state
  simp only [source.shape_defs_loop.body] at returned
  split at returned
  · rename_i checking
    split at returned
    · have cursorBound : cursor.val < program.defs.val.length := by scalar_tac
      obtain ⟨⟨spelling, body⟩, definitionCall, afterDefinition⟩ := returnedBind returned
      change Std.bind (Slice.index_usize tape.definitions.names cursor) _ = .ok outcome at afterDefinition
      obtain ⟨symbol, symbolCall, afterSymbol⟩ := returnedBind afterDefinition
      obtain ⟨matched, spellCall, afterSpell⟩ := returnedBind afterSymbol
      obtain ⟨bodyMatched, bodyCall, afterBody⟩ := returnedBind afterSpell
      obtain ⟨next, nextCall, finish⟩ := returnedBind afterBody
      cases Result.ok_injective finish
      have nextFits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have nextValue := useSpec (Usize.add_spec (x := cursor) (y := 1#usize) nextFits) nextCall
      change next.val = cursor.val + 1 at nextValue
      refine ⟨by dsimp; omega, ?_⟩
      intro ⟨success, rest⟩
      change bodyMatched = true at success
      refine ⟨checking, ?_⟩
      intro j spellingAt input here read
      change cursor.val ≤ j at here
      by_cases later : next.val ≤ j
      · exact rest j spellingAt input later read
      · have same : j = cursor.val := by omega
        subst j
        have definitionAt := useVecIndex cursorBound definitionCall
        have exactDefinition := Option.some.inj (definitionAt.symm.trans read)
        obtain ⟨exactName, exactBody⟩ := Prod.mk.inj exactDefinition
        subst spellingAt
        subst input
        have successCall := success ▸ bodyCall
        cases matched
        · simp at successCall
        · simp only [ite_true] at successCall
          obtain ⟨entry, entryCall, expressionCall⟩ := returnedBind successCall
          exact ⟨symbol, entry, useSliceIndex (by omega) symbolCall, spelled_at spellCall,
            useSliceIndex (by omega) entryCall, shape_expr_sound expressionCall⟩
    · cases Result.ok_injective returned
      refine fun success => ⟨success, ?_⟩
      intro j spelling body lower read
      change cursor.val ≤ j at lower
      have inside : j < program.defs.val.length := (List.getElem?_eq_some_iff.mp read).choose
      have : program.defs.val.length ≤ cursor.val := by scalar_tac
      exact (by omega : False).elim
  · rename_i rejected
    cases Result.ok_injective returned
    exact fun success => (rejected success).elim

private theorem shape_defs_sound {program : RawProgram} {tape : source.SourceTape}
    (names : tape.definitions.names.val.length = program.defs.val.length)
    (bodies : tape.bodies.val.length = program.defs.val.length)
    (accepted : source.shape_defs program tape = .ok true) :
    DefinitionsFrom program tape 0 := by
  have run : loop (fun state => source.shape_defs_loop.body program tape.symbols tape.sorted_symbols
      tape.terms tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2) (0#usize, true) = .ok true := accepted
  have checked := acceptedLoop _ (fun state => program.defs.val.length - state.1.val)
    (fun state => state.2 = true ∧ DefinitionsFrom program tape state.1.val)
    (defsLoopStep program tape names bodies) run
  exact checked.2

private theorem acceptedCheck {check next : Result Bool}
    (returned : Std.bind check (fun accepted => if accepted then next else .ok false) = .ok true) :
    check = .ok true ∧ next = .ok true := by
  obtain ⟨valid, checkCall, continued⟩ := returnedBind returned
  cases valid
  · simp at continued
  · exact ⟨checkCall, continued⟩

abbrev RawSort := rwlog_graph.source.SourceSortDef
abbrev RawSortCase := String × alloc.vec.Vec (Option String)
abbrev RawSortDefault := alloc.vec.Vec (String × Usize) × Option String

/-- An unrestricted argument stays unrestricted, and a named argument keeps
its exact source spelling. -/
def SortArgumentAt (symbols : Slice String) : Option String → Option Usize → Prop
  | none, none => True
  | some raw, some id => symbols.val[id.val]? = some raw
  | _, _ => False

/-- Read every typed item at the matching offset of a checked tape window. -/
def WindowItems {Raw Stored : Type} (raw : List Raw) (stored : List Stored)
    (window : source.Window) (represents : Raw → Stored → Prop) : Prop :=
  WindowAt window raw.length stored.length ∧
    ∀ j item, raw[j]? = some item →
      ∃ read, stored[window.first.val + j]? = some read ∧ represents item read

def SortCaseAt (tape : source.SourceTape) (raw : RawSortCase) (stored : source.SortCase) : Prop :=
  tape.symbols.val[stored.head.val]? = some raw.1 ∧
    WindowItems raw.2.val tape.arguments.val stored.arguments (SortArgumentAt tape.symbols)

def SortExclusionAt (symbols : Slice String) (raw : String × Usize) (stored : Usize × Usize) : Prop :=
  symbols.val[stored.1.val]? = some raw.1 ∧ stored.2 = raw.2

def SortDefaultAt (tape : source.SourceTape) (raw : RawSortDefault)
    (stored : source.SortDefault) : Prop :=
  WindowItems raw.1.val tape.exclusions.val stored.excluded (SortExclusionAt tape.symbols) ∧
    SortArgumentAt tape.symbols raw.2 stored.argument

def SortAt (tape : source.SourceTape) (raw : RawSort) (stored : source.Sort) : Prop :=
  WindowItems raw.cases.val tape.cases.val stored.cases (SortCaseAt tape) ∧
    match raw.rest, stored.rest with
    | none, none => True
    | some raw, some stored => SortDefaultAt tape raw stored
    | _, _ => False

/-- The sort tape preserves the source declaration order and every case
position, including first-match priority for repeated heads and arities. -/
structure SortsAt (program : RawProgram) (tape : source.SourceTape) : Prop where
  namesLength : tape.sort_names.val.length = program.sorts.val.length
  sortsLength : tape.sorts.val.length = program.sorts.val.length
  declaration : ∀ (j : Nat) (spelling : String) (raw : RawSort),
    program.sorts.val[j]? = some (spelling, raw) →
    ∃ (id : Usize) (stored : source.Sort), tape.sort_names.val[j]? = some id ∧
      tape.symbols.val[id.val]? = some spelling ∧ tape.sorts.val[j]? = some stored ∧
      SortAt tape raw stored

private theorem sort_argument_sound {symbols : Slice String} {raw : Option String}
    {stored : Option Usize} (accepted : source.shape_optional_name symbols raw stored = .ok true) :
    SortArgumentAt symbols raw stored := by
  cases raw <;> cases stored
  · trivial
  · simp [source.shape_optional_name] at accepted
  · simp [source.shape_optional_name] at accepted
  · exact spelled_at accepted

private def WindowSuffix {Raw Stored : Type} (raw : List Raw) (stored : List Stored)
    (window : source.Window) (represents : Raw → Stored → Prop) (start : Nat) : Prop :=
  ∀ j item, start ≤ j → raw[j]? = some item →
    ∃ read, stored[window.first.val + j]? = some read ∧ represents item read

private theorem window_loop_step {Raw Stored : Type} (raw : alloc.vec.Vec Raw) (stored : Slice Stored)
    (window : source.Window) (bounded : WindowAt window raw.val.length stored.val.length)
    (check : Raw → Stored → Result Bool) (represents : Raw → Stored → Prop)
    (sound : ∀ raw stored, check raw stored = .ok true → represents raw stored)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : (if state.2 then
      if state.1 < raw.len then
        Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Raw) raw state.1)
          (fun item => Std.bind (window.first + state.1) fun position =>
            Std.bind (Slice.index_usize stored position) fun record =>
            Std.bind (check item record) fun valid =>
            Std.bind (state.1 + 1#usize) fun next => .ok (.cont (next, valid)))
      else Result.ok (.done state.2)
      else Result.ok (.done state.2)) = .ok outcome) :
    LoopEvidence (fun state => raw.val.length - state.1.val)
      (fun state => state.2 = true ∧ WindowSuffix raw.val stored.val window represents state.1.val)
      state outcome := by
  obtain ⟨cursor, valid⟩ := state
  split at returned
  · rename_i checking
    split at returned
    · have cursorBound : cursor.val < raw.val.length := by scalar_tac
      obtain ⟨item, itemCall, afterItem⟩ := returnedBind returned
      obtain ⟨position, addCall, afterAdd⟩ := returnedBind afterItem
      obtain ⟨record, recordCall, afterRecord⟩ := returnedBind afterAdd
      obtain ⟨validRecord, checkCall, afterCheck⟩ := returnedBind afterRecord
      obtain ⟨next, nextCall, finish⟩ := returnedBind afterCheck
      cases Result.ok_injective finish
      have positionFits : window.first.val + cursor.val ≤ Usize.max := by
        have top : window.end.val ≤ Usize.max := by scalar_tac
        rcases bounded with ⟨ordered, _, length⟩
        omega
      have positionAt := useSpec (Usize.add_spec (x := window.first) (y := cursor) positionFits) addCall
      have inTape : position.val < stored.val.length := by
        rcases bounded with ⟨_, bound, length⟩
        omega
      have nextFits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have nextAt := useSpec (Usize.add_spec (x := cursor) (y := 1#usize) nextFits) nextCall
      change next.val = cursor.val + 1 at nextAt
      refine ⟨by dsimp; omega, ?_⟩
      intro ⟨success, remaining⟩
      change validRecord = true at success
      refine ⟨checking, ?_⟩
      intro j picked lower read
      change cursor.val ≤ j at lower
      by_cases later : next.val ≤ j
      · exact remaining j picked later read
      · have same : j = cursor.val := by omega
        subst j
        have found := useVecIndex cursorBound itemCall
        have sameItem := Option.some.inj (found.symm.trans read)
        subst picked
        have supplied := useSliceIndex inTape recordCall
        rw [positionAt] at supplied
        exact ⟨record, supplied, sound item record (success ▸ checkCall)⟩
    · cases Result.ok_injective returned
      refine fun success => ⟨success, ?_⟩
      intro j item lower read
      change cursor.val ≤ j at lower
      have inside : j < raw.val.length := (List.getElem?_eq_some_iff.mp read).choose
      have finished : raw.val.length ≤ cursor.val := by scalar_tac
      exact (by omega : False).elim
  · rename_i rejected
    cases Result.ok_injective returned
    exact fun success => (rejected success).elim

private theorem shape_case_sound {tape : source.SourceTape} {raw : RawSortCase} {stored : source.SortCase}
    (accepted : source.shape_case tape raw stored = .ok true) : SortCaseAt tape raw stored := by
  obtain ⟨head, arguments⟩ := raw
  unfold source.shape_case at accepted
  obtain ⟨nameCall, remaining⟩ := acceptedCheck accepted
  obtain ⟨windowCall, checked⟩ := acceptedCheck remaining
  have bounded : WindowAt stored.arguments arguments.val.length tape.arguments.val.length := by
    simpa only [alloc.vec.Vec.len_val, Slice.len_val] using covers_sound windowCall
  have run : loop (fun (state : Usize × Bool) =>
      source.shape_case_loop.body tape.symbols tape.arguments stored.arguments arguments state.1 state.2)
      (0#usize, true) = .ok true := checked
  have exactArguments := acceptedLoop _ (fun state => arguments.val.length - state.1.val)
    (fun state => state.2 = true ∧
      WindowSuffix arguments.val tape.arguments.val stored.arguments (SortArgumentAt tape.symbols) state.1.val)
    (by
      intro state outcome returned
      exact window_loop_step arguments tape.arguments stored.arguments bounded _ _
        (fun _ _ => sort_argument_sound) state outcome returned) run
  exact ⟨spelled_at nameCall, bounded, fun j item => exactArguments.2 j item (Nat.zero_le _)⟩

private theorem shape_cases_sound {tape : source.SourceTape} {raw : RawSort} {stored : source.Sort}
    (accepted : source.shape_cases tape raw stored = .ok true) :
    WindowItems raw.cases.val tape.cases.val stored.cases (SortCaseAt tape) := by
  unfold source.shape_cases at accepted
  obtain ⟨windowCall, checked⟩ := acceptedCheck accepted
  have bounded : WindowAt stored.cases raw.cases.val.length tape.cases.val.length := by
    simpa only [alloc.vec.Vec.len_val, Slice.len_val] using covers_sound windowCall
  have run : loop (fun (state : Usize × Bool) =>
      source.shape_cases_loop.body tape.symbols tape.sorted_symbols tape.terms tape.expressions tape.guards
        tape.definitions.names tape.definitions.sorted tape.bodies tape.sort_names tape.sorts tape.cases
        tape.arguments tape.exclusions tape.root raw.cases stored.cases state.1 state.2) (0#usize, true) = .ok true := checked
  have exactCases := acceptedLoop _ (fun state => raw.cases.val.length - state.1.val)
    (fun state => state.2 = true ∧
      WindowSuffix raw.cases.val tape.cases.val stored.cases (SortCaseAt tape) state.1.val)
    (by
      intro state outcome returned
      exact window_loop_step raw.cases tape.cases stored.cases bounded _ _
        (fun _ _ => shape_case_sound) state outcome returned) run
  exact ⟨bounded, fun j item => exactCases.2 j item (Nat.zero_le _)⟩

private theorem shape_default_sound {tape : source.SourceTape} {raw : RawSortDefault}
    {stored : source.SortDefault} (accepted : source.shape_default tape raw stored = .ok true) :
    SortDefaultAt tape raw stored := by
  obtain ⟨excludes, argument⟩ := raw
  unfold source.shape_default at accepted
  obtain ⟨windowCall, remaining⟩ := acceptedCheck accepted
  obtain ⟨argumentCall, checked⟩ := acceptedCheck remaining
  have bounded : WindowAt stored.excluded excludes.val.length tape.exclusions.val.length := by
    simpa only [alloc.vec.Vec.len_val, Slice.len_val] using covers_sound windowCall
  have run : loop (fun (state : Usize × Bool) =>
      source.shape_default_loop.body tape.symbols tape.exclusions stored.excluded excludes state.1 state.2)
      (0#usize, true) = .ok true := checked
  have exactExcludes := acceptedLoop _ (fun state => excludes.val.length - state.1.val)
    (fun state => state.2 = true ∧
      WindowSuffix excludes.val tape.exclusions.val stored.excluded (SortExclusionAt tape.symbols) state.1.val)
    (by
      intro state outcome returned
      refine window_loop_step excludes tape.exclusions stored.excluded bounded
        (fun raw record => if raw.2 = record.2 then source.spelled tape.symbols record.1 raw.1 else .ok false)
        _ ?_ state outcome returned
      intro item record shape
      split at shape
      · rename_i exactArity
        exact ⟨spelled_at shape, exactArity.symm⟩
      · simp at shape) run
  exact ⟨⟨bounded, fun j item => exactExcludes.2 j item (Nat.zero_le _)⟩, sort_argument_sound argumentCall⟩

private theorem shape_sort_sound {tape : source.SourceTape} {raw : RawSort} {stored : source.Sort}
    (accepted : source.shape_sort tape raw stored = .ok true) : SortAt tape raw stored := by
  unfold source.shape_sort at accepted
  obtain ⟨casesCall, defaultCall⟩ := acceptedCheck accepted
  refine ⟨shape_cases_sound casesCall, ?_⟩
  cases rawRest : raw.rest <;> cases storedRest : stored.rest <;>
    simp only [rawRest, storedRest] at defaultCall ⊢
  all_goals first | exact shape_default_sound defaultCall | simp at defaultCall

private def SortsFrom (program : RawProgram) (tape : source.SourceTape) (start : Nat) : Prop :=
  ∀ j spelling raw, start ≤ j → program.sorts.val[j]? = some (spelling, raw) →
    ∃ (id : Usize) (stored : source.Sort), tape.sort_names.val[j]? = some id ∧
      tape.symbols.val[id.val]? = some spelling ∧ tape.sorts.val[j]? = some stored ∧ SortAt tape raw stored

private theorem sorts_loop_step (program : RawProgram) (tape : source.SourceTape)
    (names : tape.sort_names.val.length = program.sorts.val.length)
    (sorts : tape.sorts.val.length = program.sorts.val.length)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : source.shape_sorts_loop.body program tape.symbols tape.sorted_symbols tape.terms
      tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments tape.exclusions tape.root state.1 state.2 = .ok outcome) :
    LoopEvidence (fun state => program.sorts.val.length - state.1.val)
      (fun state => state.2 = true ∧ SortsFrom program tape state.1.val) state outcome := by
  obtain ⟨cursor, valid⟩ := state
  simp only [source.shape_sorts_loop.body] at returned
  split at returned
  · rename_i checking
    split at returned
    · have cursorBound : cursor.val < program.sorts.val.length := by scalar_tac
      obtain ⟨⟨spelling, raw⟩, declarationCall, afterDeclaration⟩ := returnedBind returned
      change Std.bind (Slice.index_usize tape.sort_names cursor) _ = .ok outcome at afterDeclaration
      obtain ⟨symbol, symbolCall, afterSymbol⟩ := returnedBind afterDeclaration
      obtain ⟨named, spellingCall, afterName⟩ := returnedBind afterSymbol
      obtain ⟨matched, shapeCall, afterShape⟩ := returnedBind afterName
      obtain ⟨next, nextCall, finish⟩ := returnedBind afterShape
      cases Result.ok_injective finish
      have nextFits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have nextAt := useSpec (Usize.add_spec (x := cursor) (y := 1#usize) nextFits) nextCall
      change next.val = cursor.val + 1 at nextAt
      refine ⟨by dsimp; omega, ?_⟩
      intro ⟨success, rest⟩
      change matched = true at success
      refine ⟨checking, ?_⟩
      intro j nameAt selected lower read
      change cursor.val ≤ j at lower
      by_cases later : next.val ≤ j
      · exact rest j nameAt selected later read
      · have same : j = cursor.val := by omega
        subst j
        have found := useVecIndex cursorBound declarationCall
        have ⟨sameName, sameSort⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans read))
        subst nameAt
        subst selected
        have succeeded := success ▸ shapeCall
        cases named
        · simp at succeeded
        · simp only [ite_true] at succeeded
          obtain ⟨stored, sortCall, checked⟩ := returnedBind succeeded
          exact ⟨symbol, stored, useSliceIndex (by omega) symbolCall, spelled_at spellingCall,
            useSliceIndex (by omega) sortCall, shape_sort_sound checked⟩
    · cases Result.ok_injective returned
      refine fun success => ⟨success, ?_⟩
      intro j _ _ lower read
      change cursor.val ≤ j at lower
      have inside : j < program.sorts.val.length := (List.getElem?_eq_some_iff.mp read).choose
      have : program.sorts.val.length ≤ cursor.val := by scalar_tac
      exact (by omega : False).elim
  · rename_i rejected
    cases Result.ok_injective returned
    exact fun success => (rejected success).elim

private theorem shape_sorts_sound {program : RawProgram} {tape : source.SourceTape}
    (names : tape.sort_names.val.length = program.sorts.val.length)
    (sorts : tape.sorts.val.length = program.sorts.val.length)
    (accepted : source.shape_sorts program tape = .ok true) : SortsAt program tape := by
  have run : loop (fun (state : Usize × Bool) => source.shape_sorts_loop.body program tape.symbols
      tape.sorted_symbols tape.terms tape.expressions tape.guards tape.definitions.names
      tape.definitions.sorted tape.bodies tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2) (0#usize, true) = .ok true := accepted
  have exactSorts := acceptedLoop _ (fun state => program.sorts.val.length - state.1.val)
      (fun state => state.2 = true ∧ SortsFrom program tape state.1.val)
      (sorts_loop_step program tape names sorts) run
  exact ⟨names, sorts, fun j spelling raw => exactSorts.2 j spelling raw (Nat.zero_le _)⟩

/-- Acceptance relates the query and every declaration to the same checked tape. -/
structure SourceAt (program : RawProgram) (query : RawExpr) (tape : source.SourceTape) : Prop where
  names : tape.definitions.names.val.length = program.defs.val.length
  bodies : tape.bodies.val.length = program.defs.val.length
  declarations : ∀ j spelling body, program.defs.val[j]? = some (spelling, body) →
    DefinitionAt tape j spelling body
  queryAt : ExprAt tape tape.root query
  sortsAt : SortsAt program tape

theorem check_source_sound {program : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (accepted : source.check_source program query tape = .ok true) :
    SourceAt program query tape := by
  simp (config := { zetaHave := true }) only [source.check_source] at accepted
  split at accepted
  · rename_i names
    split at accepted
    · rename_i bodies
      split at accepted
      · split at accepted
        · obtain ⟨_, afterSymbols⟩ := acceptedCheck accepted
          obtain ⟨_, afterDefinitions⟩ := acceptedCheck afterSymbols
          obtain ⟨defsCall, afterDefs⟩ := acceptedCheck afterDefinitions
          obtain ⟨sortsCall, afterSortCheck⟩ := acceptedCheck afterDefs
          have nameLength : tape.definitions.names.val.length = program.defs.val.length := by scalar_tac
          have bodyLength : tape.bodies.val.length = program.defs.val.length := by scalar_tac
          exact ⟨nameLength, bodyLength, fun j spelling body read =>
            shape_defs_sound nameLength bodyLength defsCall j spelling body (Nat.zero_le _) read,
            shape_expr_sound afterSortCheck, shape_sorts_sound (by scalar_tac) (by scalar_tac) sortsCall⟩
        · simp at accepted
      · simp at accepted
    · simp at accepted
  · simp at accepted

/-- A checked call instruction selects the typed definition with that exact
spelling and the tape entry for its body. -/
theorem SourceAt.resolve_call {program : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (sourceAt : SourceAt program query tape) {position definition : Usize} {spelling : String}
    (typed : ExprAt tape position (.Call spelling))
    (read : tape.expressions.val[position.val]? = some (.Call definition)) :
    ∃ body entry, program.defs.val[definition.val]? = some (spelling, body) ∧
      tape.bodies.val[definition.val]? = some entry ∧ ExprAt tape entry body := by
  cases typed with
  | call instruction named spelled =>
    have exactDefinition := source.Instruction.Call.inj (Option.some.inj (instruction.symm.trans read))
    rw [exactDefinition] at named
    have inNames := (List.getElem?_eq_some_iff.mp named).choose
    have inDefs := sourceAt.names ▸ inNames
    cases found : program.defs.val[definition.val]? with
    | none => simp [List.getElem?_eq_getElem inDefs] at found
    | some declared =>
      obtain ⟨actual, body⟩ := declared
      obtain ⟨symbol, entry, gotName, spelledName, stored, bodyAt⟩ :=
        sourceAt.declarations definition.val actual body found
      have sameSymbol := Option.some.inj (named.symm.trans gotName)
      subst symbol
      have sameSpelling := Option.some.inj (spelledName.symm.trans spelled)
      subst actual
      exact ⟨body, entry, rfl, stored, bodyAt⟩

end RwLogVerified.SourceCertificate
