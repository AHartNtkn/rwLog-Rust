import RwLogVerified.RecurrenceCertificate

/-! Exactness of the concrete family circuit, checked against its source subdemands. -/
namespace RwLogVerified.FamilyCertificate

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (SourceAt ExprAt TermAt SpanAt RawProgram RawExpr TermRecord sourceRel sourceSpan
  returnedBind)
open DirectReference (sourceProgram)
open RwLog.Optimized.Recurrence (Summary)

def recurrencePairs (spell : Nat → Sym) (claim : recurrence.RecurrenceClaim) : PRel :=
  (Summary.mk 1).pairs ⟨spell claim.zero.val, spell claim.successor.val⟩

/-- Each circuit link denotes the relation at one earlier entry. The checker
establishes that every link traversed by a published family is well founded. -/
def pairs (spell : Nat → Sym) (entries : List family.ClaimEntry) (index : Nat) : PRel :=
  match entries[index]? with
  | none => ∅
  | some entry =>
    match entry.node with
    | .Empty => ∅
    | .Pair left right => {(.sym (spell left.val), .sym (spell right.val))}
    | .Recurrence claim => recurrencePairs spell claim
    | .Union left right =>
      if left.val < index ∧ right.val < index then
        pairs spell entries left.val ∪ pairs spell entries right.val
      else ∅
    | .Meet left right =>
      if left.val < index ∧ right.val < index then
        pairs spell entries left.val ∩ pairs spell entries right.val
      else ∅
    | .Converse child =>
      if child.val < index then (pairs spell entries child.val).inv else ∅
termination_by index

private theorem read_slice {α : Type} (values : Slice α) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values index =
      .ok values.val[index.val]? := rfl

private theorem read_vec {α : Type} (values : alloc.vec.Vec α) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values.deref index =
      .ok values.val[index.val]? := by rw [read_slice, Runtime.Term.deref_list]

private theorem cover_accepted {entries : Slice family.ClaimEntry} {index child instruction : Usize}
    (checked : family.covers entries index child instruction = .ok true) :
    child.val < index.val ∧
      ∃ entry, entries.val[child.val]? = some entry ∧ entry.instruction = instruction := by
  simp only [family.covers, read_slice] at checked
  split at checked
  · simp at checked
  · rename_i before
    have earlier : child.val < index.val := by scalar_tac
    simp only [bind_ok] at checked
    cases read : entries.val[child.val]? with
    | none => simp [read] at checked
    | some entry => exact ⟨earlier, entry, rfl, by simpa [read] using checked⟩

private theorem symbol_accepted {input : machine.Input} {term symbol : Usize}
    (checked : family.symbol input term symbol = .ok true) :
    input.terms.val[term.val]? = some (1#u8, symbol, 0#usize) := by
  simp only [family.symbol, read_vec, bind_ok] at checked
  cases read : input.terms.val[term.val]? with
  | none => simp [read] at checked
  | some actual =>
    obtain ⟨tag, number, tail⟩ := actual
    simp only [read] at checked
    change (if tag = source.SYMBOL then (if number = symbol then
      ok (decide (tail = 0#usize)) else ok false) else ok false) = ok true at checked
    split at checked
    · split at checked
      · simp_all [source.SYMBOL]
      · simp at checked
    · simp at checked

private theorem pair_meaning {input : machine.Input} {tape : source.SourceTape} {span : SourceCertificate.RawSpan}
    {left right fromId toId : Usize} {window : source.Window} {spell : Nat → Sym}
    (typed : SpanAt tape span left right window) (empty : window.first = window.end)
    (terms : tape.terms.val = input.terms.val)
    (names : ∀ {id : Usize} {text}, tape.symbols.val[id.val]? = some text → spell id.val = text)
    (fromCheck : family.symbol input left fromId = .ok true)
    (toCheck : family.symbol input right toId = .ok true) (M : Interp) :
    (sourceSpan span).denAt M = {(.sym (spell fromId.val), .sym (spell toId.val))} := by
  obtain ⟨fromText, head, fromRead⟩ :=
    RecurrenceCertificate.symbol_at typed.lhs (terms.symm ▸ symbol_accepted fromCheck)
  obtain ⟨toText, tail, toRead⟩ :=
    RecurrenceCertificate.symbol_at typed.rhs (terms.symm ▸ symbol_accepted toCheck)
  have emptySpan := RecurrenceCertificate.empty_guards typed empty
  ext point
  rcases point with ⟨l, r⟩
  simp only [sourceSpan, head, tail, emptySpan, List.map_nil, Span.denAt,
    SourceCertificate.rawPattern, Set.mem_ofPred_eq, Term.bind, List.not_mem_nil,
    false_implies, implies_true, and_true, Set.mem_singleton_iff,
    Prod.mk.injEq, names fromRead, names toRead]
  exact ⟨fun ⟨_, equal⟩ => equal, fun equal => ⟨fun _ => .sym fromText, equal⟩⟩

private def AgreeBefore (tape : source.SourceTape) (raw : RawProgram) (spell : Nat → Sym)
    (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {prior entry expr}, prior < index → entries.val[prior]? = some entry →
    ExprAt tape entry.instruction expr → pairs spell entries.val prior = (sourceProgram raw).pairs (sourceRel expr)

private theorem entry_exact {input : machine.Input} {tape : source.SourceTape}
    {raw : RawProgram} {query expr : RawExpr} {spell : Nat → Sym}
    {entries : Slice family.ClaimEntry} {index : Usize} {node : family.FamilyNode} {instruction : Usize}
    (sourceAt : SourceAt raw query tape)
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (names : ∀ {id : Usize} {text}, tape.symbols.val[id.val]? = some text → spell id.val = text)
    (found : entries.val[index.val]? = some ⟨instruction, node⟩)
    (typed : ExprAt tape instruction expr)
    (checked : family.entry_valid input entries index ⟨instruction, node⟩ = .ok true)
    (prior : AgreeBefore tape raw spell entries index.val) :
    pairs spell entries.val index.val = (sourceProgram raw).pairs (sourceRel expr) := by
  rw [pairs, found]
  simp only [family.entry_valid, read_vec, bind_ok,
    ← expressions] at checked
  have child {id goal : Usize} {body : RawExpr} (atGoal : ExprAt tape goal body)
      (accepted : family.covers entries index id goal = .ok true) :
      id.val < index.val ∧ pairs spell entries.val id.val = (sourceProgram raw).pairs (sourceRel body) := by
    obtain ⟨before, entry, read, target⟩ := cover_accepted accepted
    exact ⟨before, prior before read (target ▸ atGoal)⟩
  cases node with
  | Empty =>
    cases typed <;> simp_all [sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt]
  | Pair fromId toId =>
    cases typed with
    | span record shape =>
      simp only [record] at checked
      split at checked
      · rename_i empty
        split at checked
        · obtain ⟨first, fromCheck, toCheck⟩ := returnedBind checked
          cases first
          · simp at toCheck
          · exact (pair_meaning shape empty terms names fromCheck (by simpa using toCheck) _).symm
        · simp at checked
      · simp at checked
    | _ => simp_all
  | Recurrence claim =>
    have matched := RecurrenceCertificate.check_accepted expressions bodies terms checked
    obtain ⟨zero, successor, z, s, same⟩ := matched.exact_pairs_at sourceAt typed
    simpa [recurrencePairs, names z, names s] using same.symm
  | Union left right =>
    cases typed with
    | or record _ _ lhs rhs =>
      simp only [record] at checked
      obtain ⟨accepted, leftCheck, rightCheck⟩ := returnedBind checked
      cases accepted
      · simp at rightCheck
      · obtain ⟨l, sameLeft⟩ := child lhs leftCheck
        obtain ⟨r, sameRight⟩ := child rhs (by simpa using rightCheck)
        simp [l, r, sameLeft, sameRight, sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt]
    | _ => simp_all
  | Meet left right =>
    cases typed with
    | and record _ _ lhs rhs =>
      simp only [record] at checked
      obtain ⟨accepted, leftCheck, rightCheck⟩ := returnedBind checked
      cases accepted
      · simp at rightCheck
      · obtain ⟨l, sameLeft⟩ := child lhs leftCheck
        obtain ⟨r, sameRight⟩ := child rhs (by simpa using rightCheck)
        simp [l, r, sameLeft, sameRight, sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt]
    | _ => simp_all
  | Converse id =>
    cases typed with
    | conv record _ body =>
      simp only [record] at checked
      obtain ⟨before, meaning⟩ := child body checked
      simp [before, meaning, sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt]
    | _ => simp_all

private def LastEntry (entries : Slice family.ClaimEntry) (index : Nat) (last : Option Usize) : Prop :=
  (index = 0 ∧ last = none) ∨
    ∃ prev entry, prev + 1 = index ∧ entries.val[prev]? = some entry ∧ last = some entry.instruction

private theorem checked_loop {input : machine.Input} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym}
    (sourceAt : SourceAt raw query tape)
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (names : ∀ {id : Usize} {text}, tape.symbols.val[id.val]? = some text → spell id.val = text)
    (root : input.root = tape.root) (entries : Slice family.ClaimEntry) (index : Usize)
    (last : Option Usize) (inside : index.val ≤ entries.val.length)
    (prior : AgreeBefore tape raw spell entries index.val) (lastAt : LastEntry entries index.val last)
    (accepted : family.check_loop index input.terms input.instructions input.guards input.bodies
      input.root entries last = .ok true) :
    ∃ final, final + 1 = entries.val.length ∧
      pairs spell entries.val final = (sourceProgram raw).pairs (sourceRel query) := by
  generalize remaining : entries.val.length - index.val = rank
  induction rank using Nat.strong_induction_on generalizing index last with
  | h rank ih =>
    unfold family.check_loop at accepted
    rw [loop.eq_1] at accepted
    simp only [family.check_loop.body, read_slice, bind_ok] at accepted
    cases read : entries.val[index.val]? with
    | none =>
      have atEnd := List.getElem?_eq_none_iff.mp read
      rcases lastAt with ⟨_, rfl⟩ | ⟨prev, entry, next, recorded, rfl⟩
      · simp [read] at accepted
      · have foundRoot : entry.instruction = input.root := by simpa [read] using accepted
        exact ⟨prev, by omega, prior (by omega : prev < index.val) recorded
          (by rw [foundRoot, root]; exact sourceAt.queryAt)⟩
    | some entry =>
      simp only [read, Std.bind_assoc] at accepted
      obtain ⟨valid, tested, next⟩ := returnedBind accepted
      cases valid with
      | false => simp at next
      | true =>
        simp only [ite_true, Std.bind_assoc, bind_ok] at next
        obtain ⟨cursor, increased, stepped⟩ := returnedBind next
        have advance := UScalar.add_equiv index 1#usize
        rw [increased] at advance
        have plusOne : cursor.val = index.val + 1 := advance.2.1
        have existsEntry : index.val < entries.val.length := by
          by_contra h
          rw [List.getElem?_eq_none_iff.mpr (by omega)] at read
          contradiction
        have agrees : AgreeBefore tape raw spell entries cursor.val := by
          intro prev value expression before atEntry typed
          by_cases earlier : prev < index.val
          · exact prior earlier atEntry typed
          · have equal : prev = index.val := by omega
            subst prev
            have same := Option.some.inj (atEntry.symm.trans read)
            subst value
            cases entry
            exact entry_exact sourceAt expressions bodies terms names read typed tested prior
        have endAt : LastEntry entries cursor.val (some entry.instruction) :=
          .inr ⟨index.val, entry, plusOne.symm, read, rfl⟩
        apply ih (entries.val.length - cursor.val) (by omega) cursor (some entry.instruction)
          (by omega) agrees endAt ?_ rfl
        simpa only [family.check_loop, family.check_loop.body, read_slice, bind_ok] using stepped

/-- The accepted last node is exact for the actual root. Every compositional
node obtains its operands from earlier checked subdemands. -/
theorem check_exact {input : machine.Input} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym} {entries : Slice family.ClaimEntry}
    (sourceAt : SourceAt raw query tape)
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (names : ∀ {id : Usize} {text}, tape.symbols.val[id.val]? = some text → spell id.val = text)
    (root : input.root = tape.root) (accepted : family.check input entries = .ok true) :
    ∃ final, final + 1 = entries.val.length ∧
      pairs spell entries.val final = (sourceProgram raw).pairs (sourceRel query) := by
  unfold family.check at accepted
  dsimp only at accepted
  split at accepted
  · simp at accepted
  · exact checked_loop sourceAt expressions bodies terms names root entries 0#usize none
      (Nat.zero_le _) (fun h => (Nat.not_lt_zero _ h).elim) (.inl ⟨rfl, rfl⟩) accepted

end RwLogVerified.FamilyCertificate
