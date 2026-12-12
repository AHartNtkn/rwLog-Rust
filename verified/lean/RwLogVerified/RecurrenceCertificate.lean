import RwLog.Optimized.Recurrence
import RwLogVerified.DirectReference.Normalization

/-! Source evidence for a stride-one recurrence on the checked tape. -/

namespace RwLogVerified.RecurrenceCertificate

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (ExprAt RawExpr RawProgram RawSpan RawTerm SourceAt SpanAt TermAt returnedBind sourceRel)
open DirectReference (sourceProgram source_call_body)
open RwLog.Optimized.Recurrence (Summary recurrenceBody)

inductive RecurrenceAt (tape : source.SourceTape) (instruction zero successor : Usize) : Prop where
  | reads {definition entry seed recursive call edge : Usize}
      {seedLeft seedRight edgeLeft edgeRight head tail slot : Usize}
      {seedGuards edgeGuards : source.Window}
      (root : tape.expressions.val[instruction.val]? = some (.Call definition))
      (body : tape.bodies.val[definition.val]? = some entry)
      (choice : tape.expressions.val[entry.val]? = some (.Or seed recursive))
      (base : tape.expressions.val[seed.val]? = some (.Span seedLeft seedRight seedGuards))
      (compose : tape.expressions.val[recursive.val]? = some (.Seq call edge))
      (loopBack : tape.expressions.val[call.val]? = some (.Call definition))
      (increment : tape.expressions.val[edge.val]? = some (.Span edgeLeft edgeRight edgeGuards))
      (baseEmpty : seedGuards.first = seedGuards.end) (stepEmpty : edgeGuards.first = edgeGuards.end)
      (baseFrom : tape.terms.val[seedLeft.val]? = some (1#u8, zero, 0#usize))
      (baseTo : tape.terms.val[seedRight.val]? = some (1#u8, zero, 0#usize))
      (stepFrom : tape.terms.val[edgeLeft.val]? = some (0#u8, slot, 0#usize))
      (stepTo : tape.terms.val[edgeRight.val]? = some (2#u8, head, tail))
      (stepHead : tape.terms.val[head.val]? = some (1#u8, successor, 0#usize))
      (stepTail : tape.terms.val[tail.val]? = some (0#u8, slot, 0#usize)) :
      RecurrenceAt tape instruction zero successor

private theorem call_at {tape : source.SourceTape} {position definition : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr)
    (read : tape.expressions.val[position.val]? = some (.Call definition)) :
    ∃ symbol calledName, expr = .Call calledName ∧ tape.definitions.names.val[definition.val]? = some symbol ∧
      tape.symbols.val[symbol.val]? = some calledName := by
  cases typed <;> simp_all

private theorem or_at {tape : source.SourceTape} {position left right : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr)
    (read : tape.expressions.val[position.val]? = some (.Or left right)) :
    ∃ lhs rhs, expr = .Or lhs rhs ∧ ExprAt tape left lhs ∧ ExprAt tape right rhs := by
  cases typed <;> simp_all

private theorem seq_at {tape : source.SourceTape} {position left right : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr)
    (read : tape.expressions.val[position.val]? = some (.Seq left right)) :
    ∃ lhs rhs, expr = .Seq lhs rhs ∧ ExprAt tape left lhs ∧ ExprAt tape right rhs := by
  cases typed <;> simp_all

private theorem span_at {tape : source.SourceTape} {position left right : Usize} {expr : RawExpr}
    {window : source.Window} (typed : ExprAt tape position expr)
    (read : tape.expressions.val[position.val]? = some (.Span left right window)) :
    ∃ span, expr = .Span span ∧ SpanAt tape span left right window := by
  cases typed <;> simp_all

theorem symbol_at {tape : source.SourceTape} {position code : Usize} {term : RawTerm}
    (typed : TermAt tape.symbols tape.terms position term)
    (read : tape.terms.val[position.val]? = some (1#u8, code, 0#usize)) :
    ∃ spelling, term = .Sym spelling ∧ tape.symbols.val[code.val]? = some spelling := by
  cases typed <;> simp_all

private theorem variable_at {tape : source.SourceTape} {position slot : Usize} {term : RawTerm}
    (typed : TermAt tape.symbols tape.terms position term)
    (read : tape.terms.val[position.val]? = some (0#u8, slot, 0#usize)) :
    term = .Var slot := by
  cases typed <;> simp_all

private theorem application_at {tape : source.SourceTape} {position head tail : Usize} {term : RawTerm}
    (typed : TermAt tape.symbols tape.terms position term)
    (read : tape.terms.val[position.val]? = some (2#u8, head, tail)) :
    ∃ f a, term = .App f a ∧ TermAt tape.symbols tape.terms head f ∧ TermAt tape.symbols tape.terms tail a := by
  cases typed <;> simp_all

theorem empty_guards {tape : source.SourceTape} {span : RawSpan} {left right : Usize}
    {window : source.Window} (typed : SpanAt tape span left right window) (empty : window.first = window.end) :
    span.c.val = [] := by
  apply List.length_eq_zero_iff.mp
  have length := typed.window.2.2
  rw [empty, Nat.sub_self] at length
  exact length.symm

/-- The numeric back edge is the same typed call. Both unconstrained spans
are checked against their original slot IDs and symbol spellings. -/
theorem RecurrenceAt.source_shape {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {instruction zero successor : Usize} {expr : RawExpr}
    (checked : SourceAt raw query tape) (typed : ExprAt tape instruction expr)
    (matched : RecurrenceAt tape instruction zero successor) :
    ∃ calledName x z s, expr = .Call calledName ∧ tape.symbols.val[zero.val]? = some z ∧
      tape.symbols.val[successor.val]? = some s ∧
      (sourceProgram raw).body calledName = recurrenceBody ⟨z, s⟩ calledName x 1 := by
  cases matched with
  | @reads definition bodyEntry seedIndex recursive call edgeIndex seedLeft seedRight edgeLeft edgeRight headIndex tailIndex slot
      seedGuards edgeGuards root body choice base compose loopBack increment baseEmpty stepEmpty
      baseFrom baseTo stepFrom stepTo stepHead stepTail =>
    obtain ⟨symbol, calledName, rfl, named, spelled⟩ := call_at typed root
    obtain ⟨entry, value, entryRead, bodyAt, bodyMeaning⟩ := source_call_body checked typed root
    have sameEntry := Option.some.inj (entryRead.symm.trans body)
    subst entry
    obtain ⟨start, recur, rfl, startAt, recurAt⟩ := or_at bodyAt choice
    obtain ⟨again, transition, rfl, againAt, transitionAt⟩ := seq_at recurAt compose
    obtain ⟨symbol', calledName', rfl, named', spelled'⟩ := call_at againAt loopBack
    have sameSymbol := Option.some.inj (named'.symm.trans named)
    subst symbol'
    have sameName := Option.some.inj (spelled'.symm.trans spelled)
    subst calledName'
    obtain ⟨seed, rfl, seedAt⟩ := span_at startAt base
    obtain ⟨edge, rfl, edgeAt⟩ := span_at transitionAt increment
    obtain ⟨z, encodedFrom, zeroRead⟩ := symbol_at seedAt.lhs baseFrom
    obtain ⟨z', encodedTo, zeroRead'⟩ := symbol_at seedAt.rhs baseTo
    have sameZero := Option.some.inj (zeroRead'.symm.trans zeroRead)
    subst z'
    have leftShape := variable_at edgeAt.lhs stepFrom
    obtain ⟨head, tail, target, headAt, tailAt⟩ := application_at edgeAt.rhs stepTo
    obtain ⟨s, encodedHead, successorRead⟩ := symbol_at headAt stepHead
    have encodedTail := variable_at tailAt stepTail
    refine ⟨calledName, slot.val, z, s, rfl, zeroRead, successorRead, ?_⟩
    simp [bodyMeaning, sourceRel, SourceCertificate.sourceSpan, SourceCertificate.rawPattern,
      recurrenceBody, RwLog.Optimized.Recurrence.seed, RwLog.Optimized.Recurrence.increment,
      RwLog.Optimized.Recurrence.tower, encodedFrom, encodedTo, leftShape, target,
      encodedHead, encodedTail, empty_guards seedAt baseEmpty, empty_guards edgeAt stepEmpty]

/-- The stride-one family is the entire relation in the source program's
fixed interpretation. Both spellings come from its own checked tape. -/
theorem RecurrenceAt.exact_pairs_at {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {zero successor instruction : Usize} {expr : RawExpr} (checked : SourceAt raw query tape)
    (typed : ExprAt tape instruction expr) (matched : RecurrenceAt tape instruction zero successor) :
    ∃ z s, tape.symbols.val[zero.val]? = some z ∧ tape.symbols.val[successor.val]? = some s ∧
      (sourceProgram raw).pairs (sourceRel expr) = (Summary.mk 1).pairs ⟨z, s⟩ := by
  obtain ⟨calledName, x, z, s, rfl, zeroRead, successorRead, shape⟩ := matched.source_shape checked typed
  exact ⟨z, s, zeroRead, successorRead,
    RwLog.Optimized.Recurrence.semAt_recurrence _ _ ⟨z,s⟩ calledName x 1 shape⟩

private theorem read_slice {α : Type} (values : Slice α) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values index =
      .ok values.val[index.val]? := rfl

private theorem read_vec {α : Type} (values : alloc.vec.Vec α) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values.deref index =
      .ok values.val[index.val]? := by
  rw [read_slice]
  simp [alloc.vec.Vec.deref]

private theorem impossible (accepted : (ok false : Result Bool) = ok true) : False :=
  Bool.noConfusion (Result.ok_injective accepted)

private theorem guards_accepted {window : source.Window} {limit : Usize}
    (accepted : recurrence.empty_guards window limit = .ok true) :
    window.first = window.end := by
  unfold recurrence.empty_guards at accepted
  split at accepted
  · assumption
  · simp at accepted

private theorem atom_accepted {terms : Slice SourceCertificate.TermRecord} {position id : Usize} {tag : U8}
    (accepted : recurrence.atom terms position tag id = .ok true) :
    terms.val[position.val]? = some (tag, id, 0#usize) := by
  simp only [recurrence.atom, read_slice, bind_ok] at accepted
  cases found : terms.val[position.val]? with
  | none => simp [found] at accepted
  | some row =>
    obtain ⟨actual, key, unused⟩ := row
    by_cases tagAt : actual = tag <;> by_cases idAt : key = id <;>
      simp_all

private theorem atom_vec_accepted {terms : alloc.vec.Vec SourceCertificate.TermRecord}
    {position id : Usize} {tag : U8}
    (accepted : recurrence.atom terms.deref position tag id = .ok true) :
    terms.val[position.val]? = some (tag, id, 0#usize) := by
  simpa [alloc.vec.Vec.deref] using atom_accepted accepted

private theorem seed_accepted {input : machine.Input} {position zero : Usize}
    (accepted : recurrence.seed input position zero = .ok true) :
    ∃ left right window, input.instructions.val[position.val]? = some (.Span left right window) ∧
      window.first = window.end ∧ input.terms.val[left.val]? = some (1#u8, zero, 0#usize) ∧
      input.terms.val[right.val]? = some (1#u8, zero, 0#usize) := by
  simp only [recurrence.seed, read_vec, bind_ok, source.SYMBOL] at accepted
  generalize found : input.instructions.val[position.val]? = encoded at accepted
  cases encoded with
  | none => exact (impossible accepted).elim
  | some tag =>
    cases tag <;> try exact (impossible accepted).elim
    case Span left right window =>
      obtain ⟨empty, guards, rest⟩ := returnedBind accepted
      cases empty <;> simp at rest
      obtain ⟨leftOk, checkedLeft, rest⟩ := returnedBind rest
      cases leftOk <;> simp at rest
      exact ⟨left, right, window, rfl, guards_accepted guards, atom_vec_accepted checkedLeft, atom_vec_accepted rest⟩

private theorem edge_accepted {input : machine.Input} {position successor : Usize}
    (accepted : recurrence.edge input position successor = .ok true) :
    ∃ left right window head tail slot,
      input.instructions.val[position.val]? = some (.Span left right window) ∧
      window.first = window.end ∧ input.terms.val[left.val]? = some (0#u8, slot, 0#usize) ∧
      input.terms.val[right.val]? = some (2#u8, head, tail) ∧
      input.terms.val[head.val]? = some (1#u8, successor, 0#usize) ∧
      input.terms.val[tail.val]? = some (0#u8, slot, 0#usize) := by
  simp only [recurrence.edge, read_vec, bind_ok, source.VARIABLE, source.SYMBOL, source.APPLICATION] at accepted
  generalize found : input.instructions.val[position.val]? = encoded at accepted
  cases encoded with
  | none => exact (impossible accepted).elim
  | some tag =>
    cases tag <;> try exact (impossible accepted).elim
    case Span left right window =>
      dsimp only at accepted
      generalize leftRead : input.terms.val[left.val]? = encoded at accepted
      cases encoded with
      | none => exact (impossible accepted).elim
      | some lhs =>
        obtain ⟨leftTag, slot, unused⟩ := lhs
        dsimp only at accepted
        generalize rightRead : input.terms.val[right.val]? = encoded at accepted
        cases encoded with
        | none => exact (impossible accepted).elim
        | some rhs =>
          obtain ⟨rightTag, head, tail⟩ := rhs
          dsimp only at accepted
          obtain ⟨empty, checkedWindow, residual⟩ := returnedBind accepted
          cases empty <;> simp at residual
          split at residual
          · rename_i leftIsVar
            split at residual
            · rename_i blank
              split at residual
              · rename_i rightIsApp
                split at residual
                · split at residual
                  · obtain ⟨headOk, checkedHead, rest⟩ := returnedBind residual
                    cases headOk <;> simp at rest
                    exact ⟨left, right, window, head, tail, slot, rfl, guards_accepted checkedWindow,
                      by simpa only [leftIsVar, blank] using leftRead,
                      by simpa only [rightIsApp] using rightRead,
                      atom_vec_accepted checkedHead, atom_vec_accepted rest⟩
                  · exact (impossible residual).elim
                · exact (impossible residual).elim
              · exact (impossible residual).elim
            · exact (impossible residual).elim
          · exact (impossible residual).elim

/-- Decode acceptance by the extracted checker into exact tape reads. The
caller supplies the same checked tape arrays used by the native query. -/
theorem check_accepted {input : machine.Input} {tape : source.SourceTape}
    {instruction : Usize} {claim : recurrence.RecurrenceClaim}
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (accepted : recurrence.check input instruction claim = .ok true) :
    RecurrenceAt tape instruction claim.zero claim.successor := by
  simp only [recurrence.check, read_vec, bind_ok] at accepted
  generalize rootRead : input.instructions.val[instruction.val]? = encoded at accepted
  cases encoded with
  | none => exact (impossible accepted).elim
  | some root =>
    cases root <;> try exact (impossible accepted).elim
    case Call definition =>
      dsimp only at accepted
      generalize bodyRead : input.bodies.val[definition.val]? = encoded at accepted
      cases encoded with
      | none => exact (impossible accepted).elim
      | some entry =>
        dsimp only at accepted
        generalize choiceRead : input.instructions.val[entry.val]? = encoded at accepted
        cases encoded with
        | none => exact (impossible accepted).elim
        | some choice =>
          cases choice <;> try exact (impossible accepted).elim
          case Or left right =>
            dsimp only at accepted
            generalize seqRead : input.instructions.val[right.val]? = encoded at accepted
            cases encoded with
            | none => exact (impossible accepted).elim
            | some recursive =>
              cases recursive <;> try exact (impossible accepted).elim
              case Seq call step =>
                dsimp only at accepted
                generalize callRead : input.instructions.val[call.val]? = encoded at accepted
                cases encoded with
                | none => exact (impossible accepted).elim
                | some back =>
                  cases back <;> try exact (impossible accepted).elim
                  case Call called =>
                    dsimp only at accepted
                    split at accepted
                    · rename_i sameCall
                      obtain rfl := sameCall
                      obtain ⟨baseOk, checkedSeed, rest⟩ := returnedBind accepted
                      cases baseOk <;> simp at rest
                      obtain ⟨seedLeft, seedRight, seedWindow, base, seedEmpty, baseFrom, baseTo⟩ :=
                        seed_accepted checkedSeed
                      obtain ⟨edgeLeft, edgeRight, edgeWindow, head, tail, slot, increment,
                        edgeEmpty, stepFrom, stepTo, stepHead, stepTail⟩ := edge_accepted rest
                      exact .reads (expressions.symm ▸ rootRead) (bodies.symm ▸ bodyRead)
                        (expressions.symm ▸ choiceRead) (expressions.symm ▸ base) (expressions.symm ▸ seqRead)
                        (expressions.symm ▸ callRead) (expressions.symm ▸ increment) seedEmpty edgeEmpty
                        (terms.symm ▸ baseFrom) (terms.symm ▸ baseTo) (terms.symm ▸ stepFrom)
                        (terms.symm ▸ stepTo) (terms.symm ▸ stepHead) (terms.symm ▸ stepTail)
                    · exact (impossible accepted).elim

/-- Successful native checking authorizes one exact family at the root. -/
theorem check_exact_pairs {input : machine.Input} {tape : source.SourceTape}
    {raw : SourceCertificate.RawProgram} {query : SourceCertificate.RawExpr}
    {claim : recurrence.RecurrenceClaim}
    (checked : SourceCertificate.SourceAt raw query tape)
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (accepted : recurrence.check input tape.root claim = .ok true) :
    ∃ z s, tape.symbols.val[claim.zero.val]? = some z ∧ tape.symbols.val[claim.successor.val]? = some s ∧
      (DirectReference.sourceProgram raw).pairs (SourceCertificate.sourceRel query) =
        (RwLog.Optimized.Recurrence.Summary.mk 1).pairs ⟨z, s⟩ :=
  (check_accepted expressions bodies terms accepted).exact_pairs_at checked checked.queryAt

/-- The same whole-query equality under a chosen decoding of issued
symbol IDs. The interpretation of sorts is still the fixed source one. -/
theorem check_exact_pairs_spelled {input : machine.Input} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {claim : recurrence.RecurrenceClaim} {spell : Nat → Sym}
    (checked : SourceAt raw query tape)
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (accepted : recurrence.check input tape.root claim = .ok true)
    (names : ∀ {id text}, tape.symbols.val[id]? = some text → spell id = text) :
    (sourceProgram raw).pairs (sourceRel query) =
      (Summary.mk 1).pairs ⟨spell claim.zero.val, spell claim.successor.val⟩ := by
  obtain ⟨z, s, zeroRead, successorRead, relation⟩ := check_exact_pairs checked expressions bodies terms accepted
  simpa only [names zeroRead, names successorRead] using relation

private theorem total_bind {α β : Type} {call : Result α} {next : α → Result β}
    (returned : ∃ output, call = .ok output)
    (continues : ∀ output, ∃ answer, next output = .ok answer) :
    ∃ answer, Std.bind call next = .ok answer := by
  obtain ⟨output, called⟩ := returned
  rw [called, bind_ok]
  exact continues output

private theorem guards_total (window : source.Window) (limit : Usize) :
    ∃ accepted, recurrence.empty_guards window limit = .ok accepted := by
  unfold recurrence.empty_guards
  split <;> exact ⟨_, rfl⟩

private theorem atom_total (terms : Slice (U8 × Usize × Usize)) (position : Usize) (tag : U8) (id : Usize) :
    ∃ accepted, recurrence.atom terms position tag id = .ok accepted := by
  simp only [recurrence.atom, read_slice, bind_ok]
  split
  · exact ⟨false, rfl⟩
  · rename_i record _
    obtain ⟨actual, symbol, unused⟩ := record
    change ∃ accepted, (if actual = tag then
      if symbol = id then ok (decide (unused = 0#usize)) else ok false else ok false) = ok accepted
    split
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨false, rfl⟩

private theorem seed_total (input : machine.Input) (position zero : Usize) :
    ∃ accepted, recurrence.seed input position zero = .ok accepted := by
  simp only [recurrence.seed, read_slice, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | exact atom_total _ _ _ _
    | apply total_bind (guards_total _ _)
    | apply total_bind (atom_total _ _ _ _)
    | intro _
    | split

private theorem edge_total (input : machine.Input) (position successor : Usize) :
    ∃ accepted, recurrence.edge input position successor = .ok accepted := by
  simp only [recurrence.edge, read_slice, bind_ok]
  split
  · exact ⟨false, rfl⟩
  · rename_i instruction _
    cases instruction <;> try exact ⟨false, rfl⟩
    case Span left right guards =>
      try dsimp only
      split
      · exact ⟨false, rfl⟩
      · rename_i leftRecord _
        obtain ⟨leftTag, slot, unused⟩ := leftRecord
        split
        · exact ⟨false, rfl⟩
        · rename_i rightRecord _
          obtain ⟨rightTag, head, tail⟩ := rightRecord
          repeat' first
            | exact ⟨_, rfl⟩
            | exact atom_total _ _ _ _
            | apply total_bind (guards_total _ _)
            | apply total_bind (atom_total _ _ _ _)
            | intro _
            | split

/-- The native checker resolves every proposal. Failed syntax checks are
ordinary rejection, including out-of-range handles. -/
theorem check_total (input : machine.Input) (instruction : Usize) (claim : recurrence.RecurrenceClaim) :
    ∃ accepted, recurrence.check input instruction claim = .ok accepted := by
  simp only [recurrence.check, read_slice, bind_ok]
  repeat' first
    | exact ⟨_, rfl⟩
    | exact edge_total _ _ _
    | apply total_bind (seed_total _ _ _)
    | intro _
    | split

end RwLogVerified.RecurrenceCertificate
