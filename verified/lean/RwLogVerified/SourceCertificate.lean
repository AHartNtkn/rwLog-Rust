import Mathlib.Data.List.Lex
import RwLog.Trusted.Semantics
import RwLogVerified.Images

open Aeneas Aeneas.Std Result

namespace RwLogVerified.SourceCertificate

/-- Exact byte observation required from the caller's UTF-8 adapter. -/
def spellingBytes (spelling : String) : List U8 :=
  spelling.toByteArray.data.toList.map (fun byte => ⟨byte.toBitVec⟩)

def NameBytesAt {Names : Type} (view : rwlog_certificate.source.NameBytes Names)
    (reader : Names) : Prop :=
  ∀ raw bytes, view.bytes reader raw = .ok bytes → bytes.val = spellingBytes raw

variable {Names : Type} {view : rwlog_certificate.source.NameBytes Names} {reader : Names}

theorem spelling_bytes_injective : Function.Injective spellingBytes := by
  intro left right equal
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  have restored := congrArg (List.map (fun byte : U8 => UInt8.ofBitVec byte.bv)) equal
  simp [spellingBytes, List.map_map, Function.comp_def] at restored
  exact congrArg Array.toList restored

theorem returnedBind {α β : Type} {m : Result α} {k : α → Result β} {output : β}
    (returned : Std.bind m k = .ok output) :
    ∃ value, m = .ok value ∧ k value = .ok output := by
  induction m using Result.cases with
  | ret value => exact ⟨value, rfl, by simpa only [Std.bind_ok] using returned⟩
  | vis effect resume => simp [Std.bind_vis] at returned
  | div => simp [Std.bind_div] at returned

/-- A successful checked spelling is the exact raw String at the claimed ID. -/
theorem spelled_at (bytesAt : NameBytesAt view reader)
    {symbols : Slice String} {id : Usize} {raw : String}
    (accepted : rwlog_certificate.source.spelled view reader symbols id raw = .ok true) :
    symbols.val[id.val]? = some raw := by
  unfold rwlog_certificate.source.spelled at accepted
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice String) symbols id =
      .ok symbols.val[id.val]? := rfl
  rw [read, Std.bind_ok] at accepted
  cases storedAt : symbols.val[id.val]? with
  | none => rw [storedAt] at accepted; simp at accepted
  | some stored =>
    rw [storedAt] at accepted
    obtain ⟨rawBytes, rawRead, remaining⟩ := returnedBind accepted
    obtain ⟨storedBytes, storedRead, equal⟩ := returnedBind remaining
    have exactCompare := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
      rawBytes storedBytes (by intro x y; simp [WP.spec_ok])
    rw [equal, WP.spec_ok] at exactCompare
    have same := congrArg Slice.val (exactCompare.mp rfl)
    rw [bytesAt raw _ rawRead, bytesAt stored _ storedRead] at same
    rw [spelling_bytes_injective same]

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
    simp [source_term_record_matches, termRecord, source.VARIABLE, source.SYMBOL, source.APPLICATION] <;> repeat' split <;> simp_all [WP.spec_ok]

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

private theorem termLoopStep (bytesAt : NameBytesAt view reader)
    (symbols : Slice String) (records : Slice TermRecord)
    (current : Worklist RawTerm) (outcome : ControlFlow (Worklist RawTerm) Bool)
    (returned : source.shape_term_loop.body view reader symbols records current.1 current.2 =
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
      source.VARIABLE, source.SYMBOL, source.APPLICATION,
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
            if second = 0#usize then Std.bind (source.spelled view reader symbols first raw)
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
                ⟨.sym (by simpa [tagged, zero] using selected) (spelled_at bytesAt (success ▸ spelling)),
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

theorem shape_term_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {input : RawTerm} {atId : Usize}
    (accepted : source.shape_term view reader tape input atId = .ok true) :
    TermAt tape.symbols tape.terms atId input := by
  have run : loop (fun state => source.shape_term_loop.body view reader tape.symbols tape.terms state.1 state.2)
      (some (.mk input atId none), true) = .ok true := by
    simpa only [source.shape_term, source.visit, source.Pending.input, source.Pending.position,
      source.Pending.next, Std.bind_ok, source.shape_term_loop] using accepted
  have exactPending := acceptedLoop
    (fun state => source.shape_term_loop.body view reader tape.symbols tape.terms state.1 state.2)
    (fun state => pendingWeight state.1)
    (WorklistAt (TermAt tape.symbols tape.terms))
    (termLoopStep bytesAt tape.symbols tape.terms) run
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

private theorem spanLoopStep (bytesAt : NameBytesAt view reader)
    (tape : source.SourceTape) (raw : alloc.vec.Vec RawTerm)
    (guards : source.Window) (covers : WindowAt guards raw.val.length tape.guards.val.length)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : source.shape_span_loop.body view reader tape.symbols tape.sorted_symbols tape.terms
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
        exact ⟨term, termAt, shape_term_sound bytesAt (success ▸ shapeCall)⟩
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

theorem shape_span_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {input : RawSpan}
    {left right : Usize} {guards : source.Window}
    (accepted : source.shape_span view reader tape input left right guards = .ok true) :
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
    have run : loop (fun state => source.shape_span_loop.body view reader tape.symbols tape.sorted_symbols tape.terms
        tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
        tape.sort_names tape.sorts tape.cases tape.arguments
        tape.exclusions tape.root input.c guards state.1 state.2) (0#usize, true) = .ok true := afterRight
    have inOrder := acceptedLoop _ (fun state => input.c.val.length - state.1.val)
      (fun state => state.2 = true ∧ GuardsAt tape guards input.c state.1.val)
      (spanLoopStep bytesAt tape input.c guards
        (by simpa only [alloc.vec.Vec.len_val, Slice.len_val] using window)) run
    exact ⟨shape_term_sound bytesAt leftCall, shape_term_sound bytesAt rightCall,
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

private theorem exprLoopStep (bytesAt : NameBytesAt view reader)
    (tape : source.SourceTape) (state : Worklist RawExpr)
    (outcome : ControlFlow (Worklist RawExpr) Bool)
    (returned : source.shape_expr_loop.body view reader tape.symbols tape.sorted_symbols tape.terms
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
          exact pop matched (fun accepted => ⟨checking, .span selected (shape_span_sound bytesAt (accepted ▸ spanCall))⟩)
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
            | some symbol => Std.bind (source.spelled view reader tape.symbols symbol raw)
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
              ⟨checking, .call selected nameAt (spelled_at bytesAt (accepted ▸ spellingCall))⟩)
    · rw [ite_eq_right checking] at returned
      cases Result.ok_injective returned
      exact pop valid (fun success => (checking success).elim)

theorem shape_expr_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {input : RawExpr} {position : Usize}
    (accepted : source.shape_expr view reader tape input position = .ok true) : ExprAt tape position input := by
  have run : loop (fun state => source.shape_expr_loop.body view reader tape.symbols tape.sorted_symbols tape.terms
      tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2) (some (.mk input position none), true) = .ok true := by
    simpa only [source.shape_expr, source.visit, source.Pending.input, source.Pending.position,
      source.Pending.next, Std.bind_ok, source.shape_expr_loop] using accepted
  have exactPending := acceptedLoop _ (fun state => pendingWeight state.1) (WorklistAt (ExprAt tape))
    (exprLoopStep bytesAt tape) run
  simpa [WorklistAt, PendingAt] using exactPending

/-- The tape retains both the spelling and exact body of a typed declaration. -/
def DefinitionAt (tape : source.SourceTape) (position : Nat) (spelling : String) (body : RawExpr) : Prop :=
  ∃ symbol entry, tape.definitions.names.val[position]? = some symbol ∧
    tape.symbols.val[symbol.val]? = some spelling ∧ tape.bodies.val[position]? = some entry ∧
    ExprAt tape entry body

private def DefinitionsFrom (program : RawProgram) (tape : source.SourceTape) (first : Nat) : Prop :=
  ∀ j spelling body, first ≤ j → program.defs.val[j]? = some (spelling, body) →
    DefinitionAt tape j spelling body

private theorem defsLoopStep (bytesAt : NameBytesAt view reader)
    (program : RawProgram) (tape : source.SourceTape)
    (names : tape.definitions.names.val.length = program.defs.val.length)
    (bodies : tape.bodies.val.length = program.defs.val.length)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : source.shape_defs_loop.body view reader program tape.symbols tape.sorted_symbols tape.terms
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
          exact ⟨symbol, entry, useSliceIndex (by omega) symbolCall, spelled_at bytesAt spellCall,
            useSliceIndex (by omega) entryCall, shape_expr_sound bytesAt expressionCall⟩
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

private theorem shape_defs_sound (bytesAt : NameBytesAt view reader)
    {program : RawProgram} {tape : source.SourceTape}
    (names : tape.definitions.names.val.length = program.defs.val.length)
    (bodies : tape.bodies.val.length = program.defs.val.length)
    (accepted : source.shape_defs view reader program tape = .ok true) :
    DefinitionsFrom program tape 0 := by
  have run : loop (fun state => source.shape_defs_loop.body view reader program tape.symbols tape.sorted_symbols
      tape.terms tape.expressions tape.guards tape.definitions.names tape.definitions.sorted tape.bodies
      tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2) (0#usize, true) = .ok true := accepted
  have checked := acceptedLoop _ (fun state => program.defs.val.length - state.1.val)
    (fun state => state.2 = true ∧ DefinitionsFrom program tape state.1.val)
    (defsLoopStep bytesAt program tape names bodies) run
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

private theorem sort_argument_sound (bytesAt : NameBytesAt view reader)
    {symbols : Slice String} {raw : Option String}
    {stored : Option Usize} (accepted : source.shape_optional_name view reader symbols raw stored = .ok true) :
    SortArgumentAt symbols raw stored := by
  cases raw <;> cases stored
  · trivial
  · simp [source.shape_optional_name] at accepted
  · simp [source.shape_optional_name] at accepted
  · exact spelled_at bytesAt accepted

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

private theorem shape_case_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {raw : RawSortCase} {stored : source.SortCase}
    (accepted : source.shape_case view reader tape raw stored = .ok true) : SortCaseAt tape raw stored := by
  obtain ⟨head, arguments⟩ := raw
  unfold source.shape_case at accepted
  obtain ⟨nameCall, remaining⟩ := acceptedCheck accepted
  obtain ⟨windowCall, checked⟩ := acceptedCheck remaining
  have bounded : WindowAt stored.arguments arguments.val.length tape.arguments.val.length := by
    simpa only [alloc.vec.Vec.len_val, Slice.len_val] using covers_sound windowCall
  have run : loop (fun (state : Usize × Bool) =>
      source.shape_case_loop.body view reader tape.symbols tape.arguments stored.arguments arguments state.1 state.2)
      (0#usize, true) = .ok true := checked
  have exactArguments := acceptedLoop _ (fun state => arguments.val.length - state.1.val)
    (fun state => state.2 = true ∧
      WindowSuffix arguments.val tape.arguments.val stored.arguments (SortArgumentAt tape.symbols) state.1.val)
    (by
      intro state outcome returned
      exact window_loop_step arguments tape.arguments stored.arguments bounded _ _
        (fun _ _ => sort_argument_sound bytesAt) state outcome returned) run
  exact ⟨spelled_at bytesAt nameCall, bounded, fun j item => exactArguments.2 j item (Nat.zero_le _)⟩

private theorem shape_cases_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {raw : RawSort} {stored : source.Sort}
    (accepted : source.shape_cases view reader tape raw stored = .ok true) :
    WindowItems raw.cases.val tape.cases.val stored.cases (SortCaseAt tape) := by
  unfold source.shape_cases at accepted
  obtain ⟨windowCall, checked⟩ := acceptedCheck accepted
  have bounded : WindowAt stored.cases raw.cases.val.length tape.cases.val.length := by
    simpa only [alloc.vec.Vec.len_val, Slice.len_val] using covers_sound windowCall
  have run : loop (fun (state : Usize × Bool) =>
      source.shape_cases_loop.body view reader tape.symbols tape.sorted_symbols tape.terms tape.expressions tape.guards
        tape.definitions.names tape.definitions.sorted tape.bodies tape.sort_names tape.sorts tape.cases
        tape.arguments tape.exclusions tape.root raw.cases stored.cases state.1 state.2) (0#usize, true) = .ok true := checked
  have exactCases := acceptedLoop _ (fun state => raw.cases.val.length - state.1.val)
    (fun state => state.2 = true ∧
      WindowSuffix raw.cases.val tape.cases.val stored.cases (SortCaseAt tape) state.1.val)
    (by
      intro state outcome returned
      exact window_loop_step raw.cases tape.cases stored.cases bounded _ _
        (fun _ _ => shape_case_sound bytesAt) state outcome returned) run
  exact ⟨bounded, fun j item => exactCases.2 j item (Nat.zero_le _)⟩

private theorem shape_default_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {raw : RawSortDefault}
    {stored : source.SortDefault} (accepted : source.shape_default view reader tape raw stored = .ok true) :
    SortDefaultAt tape raw stored := by
  obtain ⟨excludes, argument⟩ := raw
  unfold source.shape_default at accepted
  obtain ⟨windowCall, remaining⟩ := acceptedCheck accepted
  obtain ⟨argumentCall, checked⟩ := acceptedCheck remaining
  have bounded : WindowAt stored.excluded excludes.val.length tape.exclusions.val.length := by
    simpa only [alloc.vec.Vec.len_val, Slice.len_val] using covers_sound windowCall
  have run : loop (fun (state : Usize × Bool) =>
      source.shape_default_loop.body view reader tape.symbols tape.exclusions stored.excluded excludes state.1 state.2)
      (0#usize, true) = .ok true := checked
  have exactExcludes := acceptedLoop _ (fun state => excludes.val.length - state.1.val)
    (fun state => state.2 = true ∧
      WindowSuffix excludes.val tape.exclusions.val stored.excluded (SortExclusionAt tape.symbols) state.1.val)
    (by
      intro state outcome returned
      refine window_loop_step excludes tape.exclusions stored.excluded bounded
        (fun raw record => if raw.2 = record.2 then source.spelled view reader tape.symbols record.1 raw.1 else .ok false)
        _ ?_ state outcome returned
      intro item record shape
      split at shape
      · rename_i exactArity
        exact ⟨spelled_at bytesAt shape, exactArity.symm⟩
      · simp at shape) run
  exact ⟨⟨bounded, fun j item => exactExcludes.2 j item (Nat.zero_le _)⟩, sort_argument_sound bytesAt argumentCall⟩

private theorem shape_sort_sound (bytesAt : NameBytesAt view reader)
    {tape : source.SourceTape} {raw : RawSort} {stored : source.Sort}
    (accepted : source.shape_sort view reader tape raw stored = .ok true) : SortAt tape raw stored := by
  unfold source.shape_sort at accepted
  obtain ⟨casesCall, defaultCall⟩ := acceptedCheck accepted
  refine ⟨shape_cases_sound bytesAt casesCall, ?_⟩
  cases rawRest : raw.rest <;> cases storedRest : stored.rest <;>
    simp only [rawRest, storedRest] at defaultCall ⊢
  all_goals first | exact shape_default_sound bytesAt defaultCall | simp at defaultCall

private def SortsFrom (program : RawProgram) (tape : source.SourceTape) (start : Nat) : Prop :=
  ∀ j spelling raw, start ≤ j → program.sorts.val[j]? = some (spelling, raw) →
    ∃ (id : Usize) (stored : source.Sort), tape.sort_names.val[j]? = some id ∧
      tape.symbols.val[id.val]? = some spelling ∧ tape.sorts.val[j]? = some stored ∧ SortAt tape raw stored

private theorem sorts_loop_step (bytesAt : NameBytesAt view reader)
    (program : RawProgram) (tape : source.SourceTape)
    (names : tape.sort_names.val.length = program.sorts.val.length)
    (sorts : tape.sorts.val.length = program.sorts.val.length)
    (state : Usize × Bool) (outcome : ControlFlow (Usize × Bool) Bool)
    (returned : source.shape_sorts_loop.body view reader program tape.symbols tape.sorted_symbols tape.terms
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
          exact ⟨symbol, stored, useSliceIndex (by omega) symbolCall, spelled_at bytesAt spellingCall,
            useSliceIndex (by omega) sortCall, shape_sort_sound bytesAt checked⟩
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

private theorem shape_sorts_sound (bytesAt : NameBytesAt view reader)
    {program : RawProgram} {tape : source.SourceTape}
    (names : tape.sort_names.val.length = program.sorts.val.length)
    (sorts : tape.sorts.val.length = program.sorts.val.length)
    (accepted : source.shape_sorts view reader program tape = .ok true) : SortsAt program tape := by
  have run : loop (fun (state : Usize × Bool) => source.shape_sorts_loop.body view reader program tape.symbols
      tape.sorted_symbols tape.terms tape.expressions tape.guards tape.definitions.names
      tape.definitions.sorted tape.bodies tape.sort_names tape.sorts tape.cases tape.arguments
      tape.exclusions tape.root state.1 state.2) (0#usize, true) = .ok true := accepted
  have exactSorts := acceptedLoop _ (fun state => program.sorts.val.length - state.1.val)
      (fun state => state.2 = true ∧ SortsFrom program tape state.1.val)
      (sorts_loop_step bytesAt program tape names sorts) run
  exact ⟨names, sorts, fun j spelling raw => exactSorts.2 j spelling raw (Nat.zero_le _)⟩

private abbrev ByteOrder := List.Lex (fun left right : U8 => left.val < right.val)

private def SharedPrefix (left right : Slice U8) (i : Usize) : Prop :=
  i.val ≤ left.val.length ∧ i.val ≤ right.val.length ∧
    (ByteOrder (left.val.drop i.val) (right.val.drop i.val) ↔ ByteOrder left.val right.val)

private theorem bytes_prefix (left right : Slice U8) :
    source.bytes_lt_loop left right 0#usize ⦃ i =>
      SharedPrefix left right i ∧
        (i.val < left.val.length → i.val < right.val.length →
          left.val[i.val]? ≠ right.val[i.val]?) ⦄ := by
  unfold source.bytes_lt_loop
  apply loop.spec_decr_nat (fun i : Usize => left.val.length - i.val) (SharedPrefix left right)
  · intro i atPrefix
    obtain ⟨leftBound, rightBound, reduced⟩ := atPrefix
    unfold source.bytes_lt_loop.body
    dsimp only
    split
    · have insideLeft : i.val < left.val.length := by scalar_tac
      split
      · have insideRight : i.val < right.val.length := by scalar_tac
        step with Slice.index_usize_spec left i insideLeft as ⟨a, readLeft⟩
        step with Slice.index_usize_spec right i insideRight as ⟨b, readRight⟩
        split
        · rename_i same
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [advanced, ← reduced, List.drop_eq_getElem_cons insideLeft,
            List.drop_eq_getElem_cons insideRight, ← readLeft, ← readRight, same]
          simp [List.cons_lex_cons_iff]
        · rename_i different
          refine (WP.spec_ok _).mpr ⟨⟨leftBound, rightBound, reduced⟩, ?_⟩
          intros
          simpa [List.getElem?_eq_getElem insideLeft, List.getElem?_eq_getElem insideRight,
            ← readLeft, ← readRight] using different
      · exact (WP.spec_ok _).mpr ⟨⟨leftBound, rightBound, reduced⟩, fun _ inside => by scalar_tac⟩
    · exact (WP.spec_ok _).mpr ⟨⟨leftBound, rightBound, reduced⟩, fun inside => by scalar_tac⟩
  · simp [SharedPrefix]

private theorem nil_order {left right : List U8} {i : Nat}
    (l : i ≤ left.length) (r : i ≤ right.length)
    (boundary : left.length ≤ i ∨ right.length ≤ i) :
    ByteOrder (left.drop i) (right.drop i) ↔ left.length < right.length := by
  rcases boundary with leftEnd | rightEnd
  · rw [List.drop_eq_nil_of_le leftEnd, ← not_iff_not, List.not_nil_lex_iff, List.drop_eq_nil_iff]
    omega
  · rw [List.drop_eq_nil_of_le rightEnd]
    simp only [List.not_lex_nil, false_iff]
    omega

/-- The native comparator implements the strict lexicographic order of the
checked UTF-8 views. -/
theorem bytes_lt_spec (left right : Slice U8) :
    source.bytes_lt left right ⦃ less => less = true ↔ ByteOrder left.val right.val ⦄ := by
  unfold source.bytes_lt
  refine WP.spec_bind (bytes_prefix left right) ?_
  intro i ⟨⟨leftBound, rightBound, reduced⟩, different⟩
  dsimp only
  split
  · have insideLeft : i.val < left.val.length := by scalar_tac
    split
    · have insideRight : i.val < right.val.length := by scalar_tac
      step with Slice.index_usize_spec left i insideLeft as ⟨a, readLeft⟩
      step with Slice.index_usize_spec right i insideRight as ⟨b, readRight⟩
      have differs : a ≠ b := by
        have h := different insideLeft insideRight
        simpa [List.getElem?_eq_getElem insideLeft, List.getElem?_eq_getElem insideRight,
          ← readLeft, ← readRight] using h
      rw [← reduced, List.drop_eq_getElem_cons insideLeft, List.drop_eq_getElem_cons insideRight,
        ← readLeft, ← readRight]
      simp [List.cons_lex_cons_iff, differs, UScalar.lt_equiv]
    · have endRight : right.val.length ≤ i.val := by scalar_tac
      refine (WP.spec_ok _).mpr ?_
      rw [← reduced, nil_order leftBound rightBound (.inr endRight)]
      simp [UScalar.lt_equiv]
  · have endLeft : left.val.length ≤ i.val := by scalar_tac
    refine (WP.spec_ok _).mpr ?_
    rw [← reduced, nil_order leftBound rightBound (.inl endLeft)]
    simp [UScalar.lt_equiv]

private theorem successful_read {α : Type} {slice : Slice α} {i : Usize} {value : α}
    (read : Slice.index_usize slice i = .ok value) : slice.val[i.val]? = some value := by
  unfold Slice.index_usize at read
  cases observed : slice.val[i.val]? with
  | none => simp [observed] at read
  | some readValue =>
    have same : readValue = value := Result.ok_injective (by simpa [observed] using read)
    exact congrArg some same

private def orderedValue {α : Type} (values : Slice α) (sorted : Slice Usize) (j : Nat) : Option α :=
  sorted.val[j]?.bind fun id => values.val[id.val]?

private def AtOrder {α : Type} (precedes : α → α → Prop)
    (values : Slice α) (sorted : Slice Usize) (j : Nat) : Prop :=
  ∃ current, orderedValue values sorted j = some current ∧
    (0 < j → ∃ previous, orderedValue values sorted (j - 1) = some previous ∧
      precedes previous current)

private abbrev SpellingOrder (left right : String) : Prop :=
  ByteOrder (spellingBytes left) (spellingBytes right)

private theorem symbol_order_sound (bytesAt : NameBytesAt view reader)
    {symbols : Slice String} {sorted : Slice Usize} {j : Usize}
    (okOrder : source.symbol_order_at view reader symbols sorted j = .ok true) :
    AtOrder SpellingOrder symbols sorted j.val := by
  simp (config := { zetaHave := true }) only [source.symbol_order_at] at okOrder
  obtain ⟨id, currentId, rest⟩ := returnedBind okOrder
  split at rest
  · simp at rest
  · rename_i validId
    have inside : id.val < symbols.val.length := by scalar_tac
    let current := symbols.val[id.val]
    have currentAt : orderedValue symbols sorted j.val = some current := by
      simp [orderedValue, successful_read currentId, List.getElem?_eq_getElem inside, current]
    refine ⟨current, currentAt, ?_⟩
    intro positive
    have nonzero : j ≠ 0#usize := by scalar_tac
    rw [ite_eq_right nonzero] at rest
    obtain ⟨previousPos, minusOne, rest⟩ := returnedBind rest
    have subtracted := Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac)
    rw [minusOne, WP.spec_ok] at subtracted
    obtain ⟨previousId, readPreviousId, rest⟩ := returnedBind rest
    obtain ⟨previous, readPrevious, rest⟩ := returnedBind rest
    obtain ⟨previousBytes, gotPreviousBytes, rest⟩ := returnedBind rest
    obtain ⟨now, readNow, rest⟩ := returnedBind rest
    obtain ⟨nowBytes, gotNowBytes, accepted⟩ := returnedBind rest
    have prevAt : orderedValue symbols sorted (j.val - 1) = some previous := by
      rw [← show previousPos.val = j.val - 1 by simpa using subtracted.1]
      simp [orderedValue, successful_read readPreviousId, successful_read readPrevious]
    have currSame : now = current := by
      exact Option.some.inj ((successful_read readNow).symm.trans (List.getElem?_eq_getElem inside))
    have exactComparison := bytes_lt_spec previousBytes nowBytes
    rw [accepted, WP.spec_ok] at exactComparison
    refine ⟨previous, prevAt, ?_⟩
    change ByteOrder (spellingBytes previous) (spellingBytes current)
    rw [← bytesAt previous _ gotPreviousBytes, ← currSame, ← bytesAt now _ gotNowBytes]
    exact exactComparison.mp rfl

private theorem accepted_order_scan (size : Usize) (check : Usize → Result Bool)
    (property : Nat → Prop) (meaning : ∀ i, check i = .ok true → property i.val)
    (accepted : loop (fun i => do
      if i < size then
        let valid ← check i
        if valid then
          let next ← i + 1#usize
          ok (.cont next)
        else ok (.done false)
      else ok (.done true)) (0#usize) = .ok true) :
    ∀ j < size.val, property j := by
  let P (i : Usize) := ∀ j, i.val ≤ j → j < size.val → property j
  intro j bounded
  refine acceptedLoop _ (fun i => size.val - i.val) P ?_ accepted j (by simp) bounded
  intro i outcome one
  split at one
  · have inside : i.val < size.val := by scalar_tac
    obtain ⟨valid, checked, next⟩ := returnedBind one
    cases valid with
    | false =>
      have terminal := Result.ok_injective next
      subst outcome
      intro impossible
      cases impossible
    | true =>
      simp only [ite_true] at next
      obtain ⟨advanced, increment, next⟩ := returnedBind next
      cases Result.ok_injective next
      have add := Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac)
      rw [increment, WP.spec_ok] at add
      have advancedAt : advanced.val = i.val + 1 := by simpa using add
      refine ⟨by change size.val - advanced.val < size.val - i.val; omega, ?_⟩
      intro farther k first bound
      by_cases earlier : k = i.val
      · exact earlier.symm ▸ meaning i checked
      · exact farther k (by omega) bound
  · cases Result.ok_injective one
    intro _ k first bound
    have passed : size.val ≤ i.val := by scalar_tac
    omega

private theorem sorted_symbols_all (bytesAt : NameBytesAt view reader)
    {symbols : Slice String} {sorted : Slice Usize}
    (accepted : source.sorted_symbols view reader symbols sorted = .ok true) :
    sorted.val.length = symbols.val.length ∧ ∀ j < sorted.val.length,
      AtOrder SpellingOrder symbols sorted j := by
  simp (config := { zetaHave := true }) only [source.sorted_symbols] at accepted
  split at accepted
  · simp at accepted
  · refine ⟨by scalar_tac, ?_⟩
    simpa using accepted_order_scan sorted.len (source.symbol_order_at view reader symbols sorted)
      (AtOrder SpellingOrder symbols sorted) (fun _ => symbol_order_sound bytesAt) accepted

private theorem ordered_between {α : Type} {values : Slice α} {precedes : α → α → Prop} {sorted : Slice Usize}
    (trans : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    (ordered : ∀ j < sorted.val.length, AtOrder precedes values sorted j)
    {i j : Nat} (earlier : i < j) (bounded : j < sorted.val.length) :
    ∃ first last, orderedValue values sorted i = some first ∧
      orderedValue values sorted j = some last ∧ precedes first last := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨last, readLast, stepOrder⟩ := ordered (j + 1) bounded
    obtain ⟨prev, readPrev, smaller⟩ := stepOrder (by omega)
    have readPrev' : orderedValue values sorted j = some prev := by simpa using readPrev
    by_cases adjacent : i = j
    · subst i
      exact ⟨prev, last, readPrev', readLast, smaller⟩
    · obtain ⟨first, found, readFirst, readFound, orderedBefore⟩ := ih (by omega) (by omega)
      have same := Option.some.inj (readFound.symm.trans readPrev')
      subst found
      exact ⟨first, last, readFirst, readLast, trans orderedBefore smaller⟩

private theorem byte_order_irrefl (list : List U8) : ¬ ByteOrder list list := by
  induction list with
  | nil => intro relation; cases relation
  | cons head rest ih => simp [List.cons_lex_cons_iff, ih]

private theorem sorted_id_bounds {α : Type} {values : Slice α} {precedes : α → α → Prop} {sorted : Slice Usize}
    (ordered : ∀ j < sorted.val.length, AtOrder precedes values sorted j)
    (j : Nat) (inside : j < sorted.val.length) : sorted.val[j].val < values.val.length := by
  obtain ⟨value, read, _⟩ := ordered j inside
  simp only [orderedValue, List.getElem?_eq_getElem inside, Option.bind_some] at read
  exact (List.getElem?_eq_some_iff.mp read).choose

private theorem sorted_ids_distinct {α : Type} {values : Slice α} {precedes : α → α → Prop} {sorted : Slice Usize}
    (irrefl : ∀ a, ¬ precedes a a)
    (trans : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    (ordered : ∀ j < sorted.val.length, AtOrder precedes values sorted j) :
    (sorted.val.map UScalar.val).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j iIn jIn before same
  have atI : i < sorted.val.length := by simpa using iIn
  have atJ : j < sorted.val.length := by simpa using jIn
  have valueSame : sorted.val[i].val = sorted.val[j].val := by simpa using same
  obtain ⟨left, right, l, r, order⟩ := ordered_between (precedes := precedes) (fun earlier later => trans earlier later) ordered before atJ
  simp only [orderedValue, List.getElem?_eq_getElem atI, List.getElem?_eq_getElem atJ,
    Option.bind_some] at l r
  rw [valueSame] at l
  have eq := Option.some.inj (l.symm.trans r)
  exact irrefl _ (eq ▸ order)

private theorem all_positions {ids : List Nat} {size : Nat}
    (distinct : ids.Nodup) (length : ids.length = size)
    (valid : ∀ id ∈ ids, id < size) :
    ∀ id < size, id ∈ ids := by
  intro id inRange
  by_contra absent
  have extended : (id :: ids).Nodup := .cons absent distinct
  have included : (id :: ids) ⊆ List.range size := by
    intro entry member
    rcases List.mem_cons.mp member with equal | member
    · exact List.mem_range.mpr (equal.symm ▸ inRange)
    · exact List.mem_range.mpr (valid entry member)
  have lengths := extended.length_le_of_subset included
  rw [List.length_cons, List.length_range, length] at lengths
  omega

private theorem ordered_values_nodup {α : Type} {values : Slice α}
    {sorted : Slice Usize} {precedes : α → α → Prop}
    (irrefl : ∀ a, ¬ precedes a a)
    (trans : ∀ {a b c}, precedes a b → precedes b c → precedes a c)
    (length : sorted.val.length = values.val.length)
    (ordered : ∀ j < sorted.val.length, AtOrder precedes values sorted j) : values.val.Nodup := by
  have coverage : ∀ id < values.val.length, ∃ (j : Nat) (atJ : j < sorted.val.length),
      sorted.val[j].val = id := by
    intro id inside
    have valid : ∀ x ∈ sorted.val.map UScalar.val, x < values.val.length := by
      intro x found
      obtain ⟨entry, member, rfl⟩ := List.mem_map.mp found
      obtain ⟨j, selected⟩ := List.mem_iff_getElem?.mp member
      have lim : j < sorted.val.length := (List.getElem?_eq_some_iff.mp selected).choose
      have same : sorted.val[j] = entry := by
        exact (List.getElem?_eq_some_iff.mp selected).choose_spec
      simpa [same] using sorted_id_bounds ordered j lim
    have found := all_positions (sorted_ids_distinct (precedes := precedes) irrefl (fun earlier later => trans earlier later) ordered) (by simpa using length) valid id inside
    obtain ⟨position, read⟩ := List.mem_iff_getElem?.mp found
    have atMapped := (List.getElem?_eq_some_iff.mp read).choose
    have index : position < sorted.val.length := by simpa using atMapped
    exact ⟨position, index, by simpa using (List.getElem?_eq_some_iff.mp read).choose_spec⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j iIn jIn before same
  obtain ⟨a, atA, idA⟩ := coverage i iIn
  obtain ⟨b, atB, idB⟩ := coverage j jIn
  have notEqual : a ≠ b := by
    intro equal
    subst b
    have : i = j := idA.symm.trans idB
    omega
  have readA : orderedValue values sorted a = some values.val[i] := by
    simp [orderedValue, List.getElem?_eq_getElem atA, idA, List.getElem?_eq_getElem iIn]
  have readB : orderedValue values sorted b = some values.val[j] := by
    simp [orderedValue, List.getElem?_eq_getElem atB, idB, List.getElem?_eq_getElem jIn]
  have distinct_order {x y : Nat} {first last : α} (earlier : x < y)
      (inBounds : y < sorted.val.length) (readFirst : orderedValue values sorted x = some first)
      (readLast : orderedValue values sorted y = some last) : first ≠ last := by
    obtain ⟨left, right, foundLeft, foundRight, order⟩ := ordered_between (precedes := precedes) (fun earlier later => trans earlier later) ordered earlier inBounds
    have l := Option.some.inj (foundLeft.symm.trans readFirst)
    have r := Option.some.inj (foundRight.symm.trans readLast)
    intro same
    exact irrefl _ (by simpa [l, r, same] using order)
  by_cases ascending : a < b
  · exact distinct_order ascending atB readA readB same
  · exact distinct_order (by omega) atA readB readA same.symm

/-- Acceptance of the native symbol order proves each spelling has exactly
one integer ID in the checked tape. -/
theorem sorted_symbol_names_distinct (bytesAt : NameBytesAt view reader)
    {symbols : Slice String} {sorted : Slice Usize}
    (accepted : source.sorted_symbols view reader symbols sorted = .ok true) : symbols.val.Nodup := by
  obtain ⟨length, ordered⟩ := sorted_symbols_all bytesAt accepted
  exact ordered_values_nodup (precedes := SpellingOrder)
    (fun spelling => byte_order_irrefl (spellingBytes spelling))
    (fun earlier later => List.lex_trans (fun ab bc => Nat.lt_trans ab bc) earlier later)
    length ordered

private abbrev DefinitionOrder (left right : Usize) : Prop := left.val < right.val

private theorem binding_order_sound {bindings : source.Bindings} {symbols i : Usize}
    (accepted : source.binding_order_at bindings symbols i = .ok true) :
    AtOrder DefinitionOrder bindings.names bindings.sorted i.val := by
  simp (config := { zetaHave := true }) only [source.binding_order_at] at accepted
  obtain ⟨id, selected, rest⟩ := returnedBind accepted
  rw [getOptional, bind_ok] at rest
  cases readCurrent : bindings.names.val[id.val]? with
  | none => simp [readCurrent] at rest
  | some current =>
    simp only [readCurrent] at rest
    split at rest
    · simp at rest
    · have currentAt : orderedValue bindings.names bindings.sorted i.val = some current := by
        simp [orderedValue, successful_read selected, readCurrent]
      refine ⟨current, currentAt, ?_⟩
      intro positive
      have nonzero : i ≠ 0#usize := by scalar_tac
      rw [ite_eq_right nonzero] at rest
      obtain ⟨prev, exactSub, rest⟩ := returnedBind rest
      obtain ⟨prevId, selectedPrev, rest⟩ := returnedBind rest
      obtain ⟨previous, readPrevious, result⟩ := returnedBind rest
      have subtracted := Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac)
      rw [exactSub, WP.spec_ok] at subtracted
      have prevAt : orderedValue bindings.names bindings.sorted (i.val - 1) = some previous := by
        rw [← show prev.val = i.val - 1 by simpa using subtracted.1]
        simp [orderedValue, successful_read selectedPrev, successful_read readPrevious]
      have smaller := Result.ok_injective result
      exact ⟨previous, prevAt, by simpa [DefinitionOrder, UScalar.lt_equiv] using smaller⟩

/-- The accepted definition index assigns a different name ID to every
declared definition. -/
theorem sorted_definition_ids_distinct {bindings : source.Bindings} {symbols : Usize}
    (accepted : source.sorted_bindings bindings symbols = .ok true) : bindings.names.val.Nodup := by
  simp (config := { zetaHave := true }) only [source.sorted_bindings] at accepted
  split at accepted
  · simp at accepted
  · have length : bindings.sorted.val.length = bindings.names.val.length := by scalar_tac
    have ordered : ∀ j < bindings.sorted.val.length,
        AtOrder DefinitionOrder bindings.names bindings.sorted j := by
      simpa using accepted_order_scan bindings.sorted.len (source.binding_order_at bindings symbols)
        (AtOrder DefinitionOrder bindings.names bindings.sorted) (fun _ => binding_order_sound) accepted
    exact ordered_values_nodup (precedes := DefinitionOrder) (fun _ => Nat.lt_irrefl _)
      (fun earlier later => Nat.lt_trans earlier later) length ordered

/-- Acceptance relates the query and every declaration to the same checked tape. -/
structure SourceAt (program : RawProgram) (query : RawExpr) (tape : source.SourceTape) : Prop where
  names : tape.definitions.names.val.length = program.defs.val.length
  bodies : tape.bodies.val.length = program.defs.val.length
  declarations : ∀ j spelling body, program.defs.val[j]? = some (spelling, body) →
    DefinitionAt tape j spelling body
  queryAt : ExprAt tape tape.root query
  sortsAt : SortsAt program tape
  uniqueSymbols : tape.symbols.val.Nodup
  uniqueDefinitions : tape.definitions.names.val.Nodup

theorem check_source_sound (bytesAt : NameBytesAt view reader)
    {program : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (accepted : source.check_source_with_names view reader program query tape = .ok true) :
    SourceAt program query tape := by
  simp (config := { zetaHave := true }) only [source.check_source_with_names] at accepted
  split at accepted
  · rename_i names
    split at accepted
    · rename_i bodies
      split at accepted
      · split at accepted
        · obtain ⟨symbolsCall, afterSymbols⟩ := acceptedCheck accepted
          obtain ⟨definitionOrder, afterDefinitions⟩ := acceptedCheck afterSymbols
          obtain ⟨defsCall, afterDefs⟩ := acceptedCheck afterDefinitions
          obtain ⟨sortsCall, afterSortCheck⟩ := acceptedCheck afterDefs
          have nameLength : tape.definitions.names.val.length = program.defs.val.length := by scalar_tac
          have bodyLength : tape.bodies.val.length = program.defs.val.length := by scalar_tac
          exact ⟨nameLength, bodyLength, fun j spelling body read =>
            shape_defs_sound bytesAt nameLength bodyLength defsCall j spelling body (Nat.zero_le _) read,
            shape_expr_sound bytesAt afterSortCheck, shape_sorts_sound bytesAt (by scalar_tac) (by scalar_tac) sortsCall,
            sorted_symbol_names_distinct bytesAt symbolsCall, sorted_definition_ids_distinct definitionOrder⟩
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

/-- Program definition names are unique on every accepted tape. -/
theorem SourceAt.definition_names_distinct {program : RawProgram} {query : RawExpr}
    {tape : source.SourceTape} (sourceAt : SourceAt program query tape) :
    (program.defs.val.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j iIn jIn before same
  have atI : i < program.defs.val.length := by simpa using iIn
  have atJ : j < program.defs.val.length := by simpa using jIn
  let left := program.defs.val[i]
  let right := program.defs.val[j]
  have sameName : left.1 = right.1 := by simpa [left, right] using same
  have fromLeft : program.defs.val[i]? = some left := List.getElem?_eq_getElem atI
  have fromRight : program.defs.val[j]? = some right := List.getElem?_eq_getElem atJ
  obtain ⟨idL, entryL, selectedL, spellingL, _, _⟩ :=
    sourceAt.declarations i left.1 left.2 fromLeft
  obtain ⟨idR, entryR, selectedR, spellingR, _, _⟩ :=
    sourceAt.declarations j right.1 right.2 fromRight
  have idLIn := (List.getElem?_eq_some_iff.mp spellingL).choose
  have sameId := sourceAt.uniqueSymbols.eq_of_getElem?_eq idLIn
    (spellingL.trans (congrArg some sameName |>.trans spellingR.symm))
  have selectedLIn := (List.getElem?_eq_some_iff.mp selectedL).choose
  have idEq : idL = idR := UScalar.eq_of_val_eq sameId
  have positions := sourceAt.uniqueDefinitions.eq_of_getElem?_eq selectedLIn
    (selectedL.trans (congrArg some idEq |>.trans selectedR.symm))
  omega

private theorem spelling_length_bound {spelling : String} {symbols : List String}
    (member : spelling ∈ symbols) : spelling.length ≤ (symbols.map String.length).sum := by
  induction symbols with
  | nil => simp at member
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp member with rfl | found
    · omega
    · have := ih found
      omega

/-- Extend a finite checked spelling table to the symbols used by the
mathematical sort and matching models. Additional codes use fresh names. -/
theorem SourceAt.name_decoding {program : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (sourceAt : SourceAt program query tape) :
    ∃ spell : Option Nat → RwLog.Sym, Function.Injective spell ∧
      ∀ id text, tape.symbols.val[id]? = some text → spell (some id) = text := by
  let tag : Option Nat → Nat := fun id => id.elim 0 (· + 1)
  have tagInj : Function.Injective tag := by
    intro left right same
    cases left <;> cases right <;> simp_all [tag]
  let get (id : Option Nat) := id.bind fun index => tape.symbols.val[index]?
  let cap := (tape.symbols.val.map String.length).sum
  let extra (id : Option Nat) := String.ofList (List.replicate (cap + tag id + 1) (Char.ofNat 0))
  have fresh (id : Option Nat) : (extra id).length = cap + tag id + 1 := by
    simp [extra, String.length_ofList]
  let spell (id : Option Nat) := (get id).getD (extra id)
  have knownLength {id : Option Nat} {text : String} (read : get id = some text) :
      text.length ≤ cap := by
    cases id with
    | none => simp [get] at read
    | some code => exact spelling_length_bound (List.mem_of_getElem? read)
  refine ⟨spell, ?_, ?_⟩
  · intro left right same
    cases readLeft : get left with
    | none =>
      cases readRight : get right with
      | none =>
        apply tagInj
        have eq : extra left = extra right := by simpa [spell, readLeft, readRight] using same
        have measured := congrArg String.length eq
        rw [fresh, fresh] at measured
        omega
      | some text =>
        have eq : extra left = text := by simpa [spell, readLeft, readRight] using same
        have measured := congrArg String.length eq
        rw [fresh] at measured
        have := knownLength readRight
        omega
    | some text =>
      cases readRight : get right with
      | none =>
        have eq : text = extra right := by simpa [spell, readLeft, readRight] using same
        have measured := congrArg String.length eq
        rw [fresh] at measured
        have := knownLength readLeft
        omega
      | some other =>
        have eq : text = other := by simpa [spell, readLeft, readRight] using same
        subst other
        cases left with
        | none => simp [get] at readLeft
        | some i =>
          cases right with
          | none => simp [get] at readRight
          | some j =>
            apply congrArg some
            change tape.symbols.val[i]? = some text at readLeft
            change tape.symbols.val[j]? = some text at readRight
            exact sourceAt.uniqueSymbols.eq_of_getElem?_eq
              ((List.getElem?_eq_some_iff.mp readLeft).choose) (readLeft.trans readRight.symm)
  · intro id text read
    simp [spell, get, read]

/-- Interpret the typed source using the same variable numbering and names
as the source checker. -/
def sourceSpan (span : RawSpan) : RwLog.Span :=
  ⟨rawPattern span.l, rawPattern span.r,
    span.c.val.map rawPattern⟩

def sourceRel : RawExpr → RwLog.Rel
  | .Zero => .zero
  | .Span span => .span (sourceSpan span)
  | .Or left right => .or (sourceRel left) (sourceRel right)
  | .And left right => .and (sourceRel left) (sourceRel right)
  | .Seq left right => .seq (sourceRel left) (sourceRel right)
  | .Conv body => .conv (sourceRel body)
  | .Call spelling => .call spelling

private theorem called_name_present {program : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (checked : SourceAt program query tape) {position : Usize} {input : RawExpr}
    (typed : ExprAt tape position input) {spelling : String} (called : spelling ∈ (sourceRel input).calls) :
    spelling ∈ program.defs.val.map Prod.fst := by
  induction typed with
  | zero => simp [sourceRel, RwLog.RelOf.calls] at called
  | span => simp [sourceRel, RwLog.RelOf.calls] at called
  | or _ _ _ _ _ lhs rhs =>
    exact (List.mem_append.mp called).elim lhs rhs
  | and _ _ _ _ _ lhs rhs =>
    exact (List.mem_append.mp called).elim lhs rhs
  | seq _ _ _ _ _ lhs rhs =>
    exact (List.mem_append.mp called).elim lhs rhs
  | conv _ _ _ next => exact next called
  | call record named spelled =>
    have same : spelling = _ := List.mem_singleton.mp called
    subst spelling
    obtain ⟨body, _, declared, _, _⟩ := checked.resolve_call (.call record named spelled) record
    exact List.mem_map.mpr ⟨(_, body), List.mem_of_getElem? declared, rfl⟩

/-- An accepted raw tape establishes the call-closure clause for the trusted
query and all original definitions. -/
theorem SourceAt.calls_defined {program : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    (checked : SourceAt program query tape) {spelling : String}
    (called : spelling ∈ (sourceRel query).calls ++
      program.defs.val.flatMap (fun declaration => (sourceRel declaration.2).calls)) :
    spelling ∈ program.defs.val.map Prod.fst := by
  rcases List.mem_append.mp called with inQuery | inBody
  · exact called_name_present checked checked.queryAt inQuery
  · obtain ⟨⟨nameAt, body⟩, member, calledInBody⟩ := List.mem_flatMap.mp inBody
    obtain ⟨index, declared⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨_, _, _, _, _, bodyAt⟩ := checked.declarations index nameAt body declared
    exact called_name_present checked bodyAt calledInBody


open rwlog_graph.lowering rwlog_graph.source_structure

private def StackAt {T : Type} (stack : Stack T) (next : List T) : Prop :=
  stack.used.val = next.length ∧
    ∃ spare, stack.slots.val = next.reverse.map some ++ spare

private theorem usePush {α : Type} {vector : alloc.vec.Vec α} {value : α}
    {after : alloc.vec.Vec α} (inside : vector.val.length < Usize.max)
    (returned : vector.push value = .ok after) : after.val = vector.val ++ [value] := by
  have spec := alloc.vec.Vec.push_spec vector value inside
  rwa [returned, WP.spec_ok] at spec

private theorem useIndexMut {α : Type} {vector : alloc.vec.Vec α} {i : Usize}
    {selected : α} {write : α → alloc.vec.Vec α} (inside : i.val < vector.val.length)
    (returned : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) vector i =
      .ok (selected, write)) :
    selected = vector.val[i.val] ∧ write = vector.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at returned
  have spec := alloc.vec.Vec.index_mut_usize_spec vector i inside
  rwa [returned, WP.spec_ok] at spec

private theorem stack_push_sound {T : Type} {before after : Stack T}
    {rest : List T} {entry : T} (known : StackAt before rest)
    (returned : stack_push before entry = .ok after) : StackAt after (entry :: rest) := by
  obtain ⟨used, spare, storage⟩ := known
  unfold stack_push at returned
  obtain ⟨slots, stored, restCall⟩ := returnedBind returned
  obtain ⟨index, advanced, finished⟩ := returnedBind restCall
  cases Result.ok_injective finished
  have addition := UScalar.add_equiv before.used 1#usize
  rw [advanced, Result.match.ok] at addition
  have count := addition.2.1
  change index.val = before.used.val + 1 at count
  have next : index.val = rest.length + 1 := by omega
  refine ⟨next, ?_⟩
  split at stored
  · rename_i full
    have length : before.slots.val.length = rest.length := by scalar_tac
    have space : before.slots.val.length < Usize.max := by scalar_tac
    have written := usePush space stored
    have spareEmpty : spare = [] := by
      have counts := congrArg List.length storage
      simp at counts
      exact List.length_eq_zero_iff.mp (by omega)
    refine ⟨[], ?_⟩
    simp [written, storage, spareEmpty]
  · rename_i room
    have slotExists : before.used.val < before.slots.val.length := by
      have maxUsed := congrArg List.length storage
      have notFull : before.used.val ≠ before.slots.val.length := by scalar_tac
      simp at maxUsed
      omega
    obtain ⟨⟨_, write⟩, indexed, finished⟩ := returnedBind stored
    cases Result.ok_injective finished
    have exactWrite := (useIndexMut slotExists indexed).2
    subst write
    cases spare with
    | nil => simp [storage, used] at slotExists
    | cons ignored restSpare =>
      refine ⟨restSpare, ?_⟩
      change (before.slots.set before.used (some entry)).val = _
      rw [alloc.vec.Vec.set_val_eq]
      simp [storage, used, List.set_append_right, List.append_assoc]

private theorem stack_pop_sound {T : Type} {before after : Stack T}
    {pending : List T} {entry : Option T} (known : StackAt before pending)
    (returned : stack_pop before = .ok (entry, after)) :
    entry = pending.head? ∧ StackAt after pending.tail := by
  obtain ⟨used, spare, storage⟩ := known
  unfold stack_pop at returned
  split at returned
  · rename_i empty
    have pendingEmpty : pending = [] := List.length_eq_zero_iff.mp (by simpa [empty] using used.symm)
    subst pending
    cases Result.ok_injective returned
    exact ⟨rfl, used, spare, storage⟩
  · rename_i notEmpty
    cases pending with
    | nil =>
      have : before.used = 0#usize := by scalar_tac
      exact (notEmpty this).elim
    | cons top rest =>
      obtain ⟨index, lowered, afterLower⟩ := returnedBind returned
      obtain ⟨⟨selected, write⟩, indexed, afterIndex⟩ := returnedBind afterLower
      have restSize : index.val = rest.length := by
        have exactSub := (useSpec
          (Usize.sub_spec (x := before.used) (y := 1#usize) (by scalar_tac)) lowered).1
        change index.val = before.used.val - 1 at exactSub
        simp at used
        omega
      have slotExists : index.val < before.slots.val.length := by
        have length := congrArg List.length storage
        simp at length
        omega
      have effect := useIndexMut slotExists indexed
      have indexAt : before.slots.val[index.val]? = some (some top) := by
        simp [storage, restSize, List.append_assoc]
      have exactSelected : selected = some top := by
        rw [effect.1]
        exact Option.some.inj ((List.getElem?_eq_getElem slotExists).symm.trans indexAt)
      subst selected
      change Result.ok (some top, { slots := write none, used := index }) = .ok (entry, after) at afterIndex
      cases Result.ok_injective afterIndex
      refine ⟨rfl, restSize, none :: spare, ?_⟩
      rw [effect.2]
      change (before.slots.set index none).val = _
      rw [alloc.vec.Vec.set_val_eq]
      simp [storage, restSize, List.append_assoc, List.set_append_right]


private def workSize {T : Type} [SizeOf T] (pending : List T) : Nat :=
  (pending.map sizeOf).sum

private theorem first_order_run {stack : Stack RawTerm} {pending : List RawTerm}
    (known : StackAt stack pending)
    (accepted : first_order_loop stack = .ok true) :
    ∀ term ∈ pending, (rawPattern term).firstOrder = true := by
  suffices ∀ size pending stack, workSize pending = size → StackAt stack pending →
    first_order_loop stack = .ok true → ∀ term ∈ pending, (rawPattern term).firstOrder = true
    from this (workSize pending) pending stack rfl known accepted
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro pending stack measure known accepted
    unfold first_order_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨outcome, stepped, continued⟩ := returnedBind accepted
    unfold first_order_loop.body at stepped
    obtain ⟨⟨next, rest⟩, popping, afterPop⟩ := returnedBind stepped
    obtain ⟨atHead, atTail⟩ := stack_pop_sound known popping
    cases pending with
    | nil => simp
    | cons head tail =>
      change next = some head at atHead
      subst next
      have afterNext {next : Stack RawTerm}
          (stepAt : outcome = .cont next) {terms : List RawTerm}
          (remaining : StackAt next terms) (decreases : workSize terms < size) :
          ∀ term ∈ terms, (rawPattern term).firstOrder = true := by
        subst outcome
        exact ih (workSize terms) decreases terms next rfl remaining continued
      have removed : workSize tail < size := by
        rw [← measure]
        cases head <;>
          simp only [workSize, List.map_cons, List.sum_cons, rwlog_graph.source.SourceTerm.Var.sizeOf_spec,
            rwlog_graph.source.SourceTerm.Sym.sizeOf_spec, rwlog_graph.source.SourceTerm.App.sizeOf_spec] <;>
          omega
      intro term member
      cases head with
      | Var slot =>
        rcases List.mem_cons.mp member with same | before
        · subst term
          rfl
        · exact afterNext (Result.ok_injective afterPop).symm atTail removed term before
      | Sym spelling =>
        rcases List.mem_cons.mp member with same | before
        · subst term
          rfl
        · exact afterNext (Result.ok_injective afterPop).symm atTail removed term before
      | App fn arg =>
        cases fn with
        | Var slot =>
          obtain ⟨found, restricted, decision⟩ := returnedBind afterPop
          have rejected : found = true := (Result.ok_injective restricted).symm
          subst found
          have impossible : outcome = .done false := (Result.ok_injective decision).symm
          subst outcome
          simp at continued
        | Sym spelling =>
          obtain ⟨found, restricted, decision⟩ := returnedBind afterPop
          have acceptedHead : found = false := (Result.ok_injective restricted).symm
          subst found
          simp only [Bool.false_eq_true, ite_false] at decision
          obtain ⟨tailArg, pushedArg, afterArg⟩ := returnedBind decision
          obtain ⟨expanded, pushedHead, finished⟩ := returnedBind afterArg
          have next := stack_push_sound (stack_push_sound atTail pushedArg) pushedHead
          have weight : workSize (.Sym spelling :: arg :: tail) < size := by
            rw [← measure]
            simp only [workSize, List.map_cons, List.sum_cons, rwlog_graph.source.SourceTerm.App.sizeOf_spec]
            omega
          have checked := afterNext (Result.ok_injective finished).symm next weight
          rcases List.mem_cons.mp member with same | before
          · subst term
            have argument := checked arg (by simp)
            simpa [rawPattern, RwLog.Term.firstOrder] using argument
          · exact checked term (by simp [before])
        | App left right =>
          obtain ⟨found, restricted, decision⟩ := returnedBind afterPop
          have acceptedHead : found = false := (Result.ok_injective restricted).symm
          subst found
          simp only [Bool.false_eq_true, ite_false] at decision
          obtain ⟨tailArg, pushedArg, afterArg⟩ := returnedBind decision
          obtain ⟨expanded, pushedHead, finished⟩ := returnedBind afterArg
          have next := stack_push_sound (stack_push_sound atTail pushedArg) pushedHead
          have weight : workSize (.App left right :: arg :: tail) < size := by
            rw [← measure]
            simp only [workSize, List.map_cons, List.sum_cons, rwlog_graph.source.SourceTerm.App.sizeOf_spec]
            omega
          have checked := afterNext (Result.ok_injective finished).symm next weight
          rcases List.mem_cons.mp member with same | before
          · subst term
            have argument := checked arg (by simp)
            have function := checked (.App left right) (by simp)
            change RwLog.Term.firstOrder (rawPattern (.App left right)) = true at function
            simpa only [rawPattern, RwLog.Term.firstOrder, Bool.and_eq_true] using
              (show (RwLog.Term.app (rawPattern left) (rawPattern right)).firstOrder = true ∧
                (rawPattern arg).firstOrder = true from ⟨function, argument⟩)
          · exact checked term (by simp [before])

theorem structure_first_order_sound {term : RawTerm}
    (accepted : first_order term = .ok true) : (rawPattern term).firstOrder = true := by
  unfold first_order at accepted
  obtain ⟨stack, pushed, checked⟩ := returnedBind accepted
  have initial : StackAt ({ slots := alloc.vec.Vec.new (Option RawTerm), used := 0#usize } : Stack RawTerm) [] :=
    ⟨rfl, [], rfl⟩
  exact first_order_run (stack_push_sound initial pushed) checked term List.mem_cons_self


private theorem check_span_walk {guards : alloc.vec.Vec RawTerm} {initial : Usize}
    (accepted : check_span_loop guards initial = .ok true) :
    ∀ j term, initial.val ≤ j → guards.val[j]? = some term → (rawPattern term).isAtom = true := by
  unfold check_span_loop at accepted
  apply acceptedLoop _ (fun cursor => guards.val.length - cursor.val)
    (fun cursor => ∀ j term, cursor.val ≤ j → guards.val[j]? = some term →
      (rawPattern term).isAtom = true) ?_ accepted
  intro cursor outcome returned
  unfold check_span_loop.body at returned
  dsimp only at returned
  split at returned
  · have cursorBound : cursor.val < guards.val.length := by scalar_tac
    obtain ⟨guard, readGuard, afterGuard⟩ := returnedBind returned
    have continues {guard : RawTerm}
        (observed : guards.val[cursor.val]? = some guard)
        (atom : (rawPattern guard).firstOrder = true → (rawPattern guard).isAtom = true)
        (run : Std.bind (first_order guard) (fun checked => if checked then
          Std.bind (cursor + 1#usize) (fun next => .ok (.cont next))
          else .ok (.done false)) = .ok outcome) :
        LoopEvidence (fun cursor => guards.val.length - cursor.val)
          (fun cursor => ∀ j term, cursor.val ≤ j → guards.val[j]? = some term →
            (rawPattern term).isAtom = true) cursor outcome := by
      obtain ⟨checked, shapeCall, afterShape⟩ := returnedBind run
      cases checked
      · change Result.ok (.done false) = .ok outcome at afterShape
        cases Result.ok_injective afterShape
        intro rejected
        contradiction
      change Std.bind (cursor + 1#usize) (fun next => .ok (.cont next)) = .ok outcome at afterShape
      obtain ⟨next, nextCall, continued⟩ := returnedBind afterShape
      cases Result.ok_injective continued
      have fits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have nextExact := useSpec (Usize.add_spec (x := cursor) (y := 1#usize) fits) nextCall
      change next.val = cursor.val + 1 at nextExact
      refine ⟨by dsimp; omega, ?_⟩
      intro rest j term lower stored
      by_cases later : next.val ≤ j
      · exact rest j term later stored
      · have same : j = cursor.val := by omega
        subst j
        have selected := Option.some.inj (observed.symm.trans stored)
        subst term
        exact atom (structure_first_order_sound shapeCall)
    cases guard with
    | Var raw =>
      simp only [Std.bind_ok, ite_true] at afterGuard
      cases Result.ok_injective afterGuard
      intro rejected
      contradiction
    | Sym spelling =>
      simp only [Std.bind_ok, Bool.false_eq_true, ite_false] at afterGuard
      exact continues (useVecIndex cursorBound readGuard) (fun h => h) afterGuard
    | App left right =>
      simp only [Std.bind_ok, Bool.false_eq_true, ite_false] at afterGuard
      exact continues (useVecIndex cursorBound readGuard) (fun h => h) afterGuard
  · have finished : outcome = .done true := (Result.ok_injective returned).symm
    subst outcome
    intro _ j term lower observed
    have noMore : guards.val.length ≤ cursor.val := by scalar_tac
    have present : j < guards.val.length := (List.getElem?_eq_some_iff.mp observed).choose
    exact (by omega : False).elim

theorem structure_span_sound {input : RawSpan}
    (accepted : check_span input = .ok true) : (sourceSpan input).firstOrder = true := by
  unfold check_span at accepted
  obtain ⟨left, remainder⟩ := acceptedCheck accepted
  obtain ⟨right, guards⟩ := acceptedCheck remainder
  simp only [sourceSpan, RwLog.Span.firstOrder, Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨⟨structure_first_order_sound left, structure_first_order_sound right⟩, ?_⟩
  rintro _ ⟨term, present, rfl⟩
  obtain ⟨j, observed⟩ := List.mem_iff_getElem?.mp present
  exact check_span_walk guards j term (Nat.zero_le j) observed


private theorem check_expr_run {I : Type} (index : DefinitionNames I) (names : I)
    {stack : Stack RawExpr} {pending : List RawExpr}
    (known : StackAt stack pending) (accepted : check_expr_loop index names stack = .ok (.Ok ())) :
    ∀ input ∈ pending, ∀ span ∈ (sourceRel input).spans, span.firstOrder = true := by
  suffices ∀ size pending stack, workSize pending = size → StackAt stack pending →
    check_expr_loop index names stack = .ok (.Ok ()) →
    ∀ input ∈ pending, ∀ span ∈ (sourceRel input).spans, span.firstOrder = true
    from this (workSize pending) pending stack rfl known accepted
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro pending stack measure known accepted
    unfold check_expr_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨outcome, stepped, continued⟩ := returnedBind accepted
    unfold check_expr_loop.body at stepped
    obtain ⟨⟨next, rest⟩, popping, afterPop⟩ := returnedBind stepped
    obtain ⟨atHead, atTail⟩ := stack_pop_sound known popping
    cases pending with
    | nil => simp
    | cons head tail =>
      change next = some head at atHead
      subst next
      have checked {next : Stack RawExpr}
          (stepAt : outcome = .cont next) {terms : List RawExpr}
          (remaining : StackAt next terms) (decreases : workSize terms < size) :
          ∀ term ∈ terms, ∀ span ∈ (sourceRel term).spans, span.firstOrder = true := by
        subst outcome
        exact ih (workSize terms) decreases terms next rfl remaining continued
      have removed : workSize tail < size := by
        rw [← measure]
        cases head <;>
          simp only [workSize, List.map_cons, List.sum_cons, rwlog_graph.source.Expr.Zero.sizeOf_spec,
            rwlog_graph.source.Expr.Span.sizeOf_spec, rwlog_graph.source.Expr.Or.sizeOf_spec,
            rwlog_graph.source.Expr.And.sizeOf_spec, rwlog_graph.source.Expr.Seq.sizeOf_spec,
            rwlog_graph.source.Expr.Conv.sizeOf_spec, rwlog_graph.source.Expr.Call.sizeOf_spec] <;> omega
      have pair (lhs rhs : RawExpr)
          (nodes : sizeOf head = 1 + sizeOf lhs + sizeOf rhs)
          (spans : (sourceRel head).spans = (sourceRel lhs).spans ++ (sourceRel rhs).spans)
          (addition : Std.bind (stack_push rest rhs) (fun pushed =>
            Std.bind (stack_push pushed lhs) (fun expanded => .ok (.cont expanded))) = .ok outcome) :
          ∀ input ∈ head :: tail, ∀ span ∈ (sourceRel input).spans, span.firstOrder = true := by
        obtain ⟨_, pushedRight, afterRight⟩ := returnedBind addition
        obtain ⟨_, pushedLeft, offered⟩ := returnedBind afterRight
        have owned := stack_push_sound (stack_push_sound atTail pushedRight) pushedLeft
        have decrease : workSize (lhs :: rhs :: tail) < size := by
          rw [← measure]
          simp only [workSize, List.map_cons, List.sum_cons, nodes]
          omega
        have both := checked (Result.ok_injective offered).symm owned decrease
        intro input member span having
        rcases List.mem_cons.mp member with same | before
        · subst input
          rw [spans] at having
          rcases List.mem_append.mp having with left | right
          · exact both lhs (by simp) span left
          · exact both rhs (by simp) span right
        · exact both input (by simp [before]) span having
      cases head with
      | Zero =>
        intro input member span having
        rcases List.mem_cons.mp member with same | previous
        · subst input
          simp [sourceRel, RwLog.RelOf.spans] at having
        · exact checked (Result.ok_injective afterPop).symm atTail removed input previous span having
      | Span raw =>
        obtain ⟨valid, checkedSpan, receipt⟩ := returnedBind afterPop
        cases valid
        · have abort : outcome = .done (.Err .NonFirstOrderSpan) := (Result.ok_injective receipt).symm
          subst outcome
          simp at continued
        intro input member span having
        rcases List.mem_cons.mp member with same | previous
        · subst input
          have exactly : span = sourceSpan raw := List.mem_singleton.mp having
          subst span
          exact structure_span_sound checkedSpan
        · exact checked (Result.ok_injective receipt).symm atTail removed input previous span having
      | Or left right =>
        exact pair left right (rwlog_graph.source.Expr.Or.sizeOf_spec left right) rfl afterPop
      | And left right =>
        exact pair left right (rwlog_graph.source.Expr.And.sizeOf_spec left right) rfl afterPop
      | Seq left right =>
        exact pair left right (rwlog_graph.source.Expr.Seq.sizeOf_spec left right) rfl afterPop
      | Conv child =>
        obtain ⟨_, pushed, receipt⟩ := returnedBind afterPop
        have extended := stack_push_sound atTail pushed
        have decrease : workSize (child :: tail) < size := by
          rw [← measure]
          simp only [workSize, List.map_cons, List.sum_cons, rwlog_graph.source.Expr.Conv.sizeOf_spec]
          omega
        have subtree := checked (Result.ok_injective receipt).symm extended decrease
        intro input member span having
        rcases List.mem_cons.mp member with same | previous
        · subst input
          exact subtree child (by simp) span having
        · exact subtree input (by simp [previous]) span having
      | Call spelling =>
        obtain ⟨defined, _, receipt⟩ := returnedBind afterPop
        cases defined
        · have abort : outcome = .done (.Err (.UndefinedCall spelling)) := (Result.ok_injective receipt).symm
          subst outcome
          simp at continued
        intro input member span having
        rcases List.mem_cons.mp member with same | previous
        · subst input
          simp [sourceRel, RwLog.RelOf.spans] at having
        · exact checked (Result.ok_injective receipt).symm atTail removed input previous span having

theorem structure_expr_spans_sound {I : Type} {index : DefinitionNames I} {names : I}
    {input : RawExpr} (accepted : check_expr index input names = .ok (.Ok ())) :
    ∀ span ∈ (sourceRel input).spans, span.firstOrder = true := by
  unfold check_expr at accepted
  obtain ⟨stack, pushed, checked⟩ := returnedBind accepted
  have initial : StackAt ({ slots := alloc.vec.Vec.new (Option RawExpr), used := 0#usize } : Stack RawExpr) [] :=
    ⟨rfl, [], rfl⟩
  exact check_expr_run index names (stack_push_sound initial pushed) checked input List.mem_cons_self


private theorem check_bodies_run {I : Type} (index : DefinitionNames I) (names : I)
    {defs : Slice (String × RawExpr)} {initial : Usize}
    (inside : initial.val ≤ defs.val.length)
    (accepted : check_bodies_loop index defs names initial = .ok (.Ok ())) :
    ∀ j pair, initial.val ≤ j → defs.val[j]? = some pair →
      ∀ span ∈ (sourceRel pair.2).spans, span.firstOrder = true := by
  suffices ∀ size cursor, defs.val.length - cursor.val = size → cursor.val ≤ defs.val.length →
    check_bodies_loop index defs names cursor = .ok (.Ok ()) →
    ∀ j pair, cursor.val ≤ j → defs.val[j]? = some pair →
      ∀ span ∈ (sourceRel pair.2).spans, span.firstOrder = true
    from this (defs.val.length - initial.val) initial rfl inside accepted
  intro size
  induction size using Nat.strong_induction_on with
  | h size ih =>
    intro cursor counted inside accepted j pair lower read span member
    have present : j < defs.val.length := (List.getElem?_eq_some_iff.mp read).choose
    have cursorBound : cursor.val < defs.val.length := by omega
    unfold check_bodies_loop at accepted
    rw [loop.eq_1] at accepted
    obtain ⟨outcome, stepped, continued⟩ := returnedBind accepted
    unfold check_bodies_loop.body at stepped
    have more : cursor ≠ defs.len := by scalar_tac
    dsimp only at stepped
    rw [ite_eq_right more] at stepped
    obtain ⟨⟨spelling, body⟩, readCall, afterRead⟩ := returnedBind stepped
    obtain ⟨validation, checkedBody, afterBody⟩ := returnedBind afterRead
    cases validation with
    | Err reason =>
      have abort : outcome = .done (.Err reason) := (Result.ok_injective afterBody).symm
      subst outcome
      simp at continued
    | Ok done =>
      cases done
      obtain ⟨next, increment, offered⟩ := returnedBind afterBody
      cases Result.ok_injective offered
      have fits : cursor.val + (1#usize).val ≤ Usize.max := by scalar_tac
      have progressed := useSpec (Usize.add_spec (x := cursor) (y := 1#usize) fits) increment
      change next.val = cursor.val + 1 at progressed
      by_cases later : next.val ≤ j
      · exact ih (defs.val.length - next.val) (by omega) next rfl (by omega) continued
          j pair later read span member
      · have current : j = cursor.val := by omega
        subst j
        have readHere := useSliceIndex cursorBound readCall
        have same := Option.some.inj (readHere.symm.trans read)
        subst pair
        exact structure_expr_spans_sound checkedBody span member


/-- Successful native structure validation checks every span in the typed
query and in each declared body. The statement is independent of the name
index implementation because the call branch performs no span work. -/
theorem structure_check_spans_sound {I : Type} {index : DefinitionNames I} {before after : I}
    {defs : Slice (String × RawExpr)} {query : RawExpr}
    (checked : rwlog_graph.source_structure.check index defs query before = .ok (.Ok (), after)) :
    ∀ span ∈ (sourceRel query).spans ++ defs.val.flatMap (fun entry => (sourceRel entry.2).spans),
      span.firstOrder = true := by
  unfold rwlog_graph.source_structure.check at checked
  obtain ⟨⟨result, names⟩, _, checkedNames⟩ := returnedBind checked
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at checkedNames
  | Ok done =>
    cases done
    obtain ⟨branch, taken, afterBranch⟩ := returnedBind checkedNames
    change Result.ok (.Continue ()) = .ok branch at taken
    cases Result.ok_injective taken
    obtain ⟨queryStatus, queryCall, checkedQuery⟩ := returnedBind afterBranch
    cases queryStatus with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at checkedQuery
    | Ok done =>
      cases done
      obtain ⟨branch, taken, afterBranch⟩ := returnedBind checkedQuery
      change Result.ok (.Continue ()) = .ok branch at taken
      cases Result.ok_injective taken
      obtain ⟨result, bodiesCall, finished⟩ := returnedBind afterBranch
      cases Result.ok_injective finished
      intro span member
      rcases List.mem_append.mp member with inQuery | inDefinitions
      · exact structure_expr_spans_sound queryCall span inQuery
      · obtain ⟨pair, found, inBody⟩ := List.mem_flatMap.mp inDefinitions
        obtain ⟨j, declared⟩ := List.mem_iff_getElem?.mp found
        exact check_bodies_run index _ (Nat.zero_le _) bodiesCall j pair (Nat.zero_le _) declared span inBody


end RwLogVerified.SourceCertificate
