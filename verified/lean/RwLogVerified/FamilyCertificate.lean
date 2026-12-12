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
    | .Alias child =>
      if child.val < index then pairs spell entries child.val else ∅
    | .Join left right key =>
      if left.val < index ∧ right.val < index then
        {p | (p.1, .sym (spell key.val)) ∈ pairs spell entries left.val ∧
          (.sym (spell key.val), p.2) ∈ pairs spell entries right.val}
      else ∅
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

private def commonKey (left right : Option Usize) : Option Usize :=
  if left = right then left else none

private def preferKey (left right : Option Usize) : Option Usize :=
  match left with
  | some _ => left
  | none => right

private theorem same_key (left right : Option Usize) :
    family.same_key left right = .ok (decide (left = right)) := by
  cases left <;> cases right <;> simp [family.same_key]

private theorem or_key (left right : Option Usize) : family.or_key left right = .ok (commonKey left right) := by
  simp [family.or_key, commonKey, same_key]
  split <;> rfl

private theorem and_key (left right : Option Usize) : family.and_key left right = .ok (preferKey left right) := by
  cases left <;> rfl

/-- The checked key evidence is shared by circuit composition and by the
upper-bound facts issued to subsequent demands. -/
private inductive NodeKeys (entries : Slice family.ClaimEntry) : family.FamilyNode → family.ColumnKeys → Prop where
  | empty : NodeKeys entries .Empty ⟨none, none⟩
  | pair (left right : Usize) : NodeKeys entries (.Pair left right) ⟨some left, some right⟩
  | recurrence (claim : recurrence.RecurrenceClaim) : NodeKeys entries (.Recurrence claim) ⟨some claim.zero, none⟩
  | union {left right : Usize} {a b : family.ClaimEntry}
      (l : entries.val[left.val]? = some a) (r : entries.val[right.val]? = some b) :
      NodeKeys entries (.Union left right) ⟨commonKey a.keys.left b.keys.left, commonKey a.keys.right b.keys.right⟩
  | meet {left right : Usize} {a b : family.ClaimEntry}
      (l : entries.val[left.val]? = some a) (r : entries.val[right.val]? = some b) :
      NodeKeys entries (.Meet left right) ⟨preferKey a.keys.left b.keys.left, preferKey a.keys.right b.keys.right⟩
  | converse {child : Usize} {a : family.ClaimEntry} (read : entries.val[child.val]? = some a) :
      NodeKeys entries (.Converse child) ⟨a.keys.right, a.keys.left⟩
  | forward {child : Usize} {a : family.ClaimEntry} (read : entries.val[child.val]? = some a) :
      NodeKeys entries (.Alias child) a.keys
  | join {left right key : Usize} {a b : family.ClaimEntry}
      (l : entries.val[left.val]? = some a) (r : entries.val[right.val]? = some b)
      (fixed : a.keys.right = some key ∨ b.keys.left = some key) :
      NodeKeys entries (.Join left right key) ⟨a.keys.left, b.keys.right⟩

private theorem keys_accepted {entries : Slice family.ClaimEntry} {node : family.FamilyNode}
    {keys : family.ColumnKeys} (checked : family.column_keys entries node = .ok (some keys)) :
    NodeKeys entries node keys := by
  cases node with
  | Empty =>
    simp [family.column_keys] at checked
    subst keys
    exact .empty
  | Pair left right =>
    simp [family.column_keys] at checked
    subst keys
    exact .pair left right
  | Recurrence claim =>
    simp [family.column_keys] at checked
    subst keys
    exact .recurrence claim
  | Union left right =>
    cases l : entries.val[left.val]? <;> cases r : entries.val[right.val]? <;>
      simp [family.column_keys, read_slice, l, r, or_key] at checked
    subst keys
    exact .union l r
  | Meet left right =>
    cases l : entries.val[left.val]? <;> cases r : entries.val[right.val]? <;>
      simp [family.column_keys, read_slice, l, r, and_key] at checked
    subst keys
    exact .meet l r
  | Converse child =>
    cases read : entries.val[child.val]? <;> simp [family.column_keys, read_slice, read] at checked
    subst keys
    exact .converse read
  | Alias child =>
    cases read : entries.val[child.val]? <;> simp [family.column_keys, read_slice, read] at checked
    subst keys
    exact .forward read
  | Join left right key =>
    cases l : entries.val[left.val]? with
    | none => simp [family.column_keys, read_slice, l] at checked
    | some a =>
      cases r : entries.val[right.val]? with
      | none => simp [family.column_keys, read_slice, l, r] at checked
      | some b =>
        by_cases bound : a.keys.right = some key
        · simp [family.column_keys, read_slice, l, r, same_key, bound] at checked
          subst keys
          exact .join l r (.inl bound)
        · by_cases second : b.keys.left = some key
          · simp [family.column_keys, read_slice, l, r, same_key, second] at checked
            subst keys
            exact .join l r (.inr second)
          · simp [family.column_keys, read_slice, l, r, same_key, bound, second] at checked

private theorem entry_receipts {input : machine.Input} {entries : Slice family.ClaimEntry}
    {index : Usize} {entry : family.ClaimEntry}
    (validated : family.entry_valid input entries index entry = .ok true) :
    family.source_valid input entries index entry = .ok true ∧ NodeKeys entries entry.node entry.keys := by
  unfold family.entry_valid at validated
  obtain ⟨accepted, source, checked⟩ := returnedBind validated
  cases accepted with
  | false => simp at checked
  | true =>
    simp only [ite_true] at checked
    obtain ⟨state, computed, compared⟩ := returnedBind checked
    cases state with
    | none => simp at compared
    | some keys =>
      by_cases left : entry.keys.left = keys.left
      · have right : entry.keys.right = keys.right := by simpa [same_key, left] using compared
        have same : entry.keys = keys := by
          cases entryAt : entry.keys
          cases keys
          simpa [entryAt] using And.intro left right
        rw [← same] at computed
        exact ⟨source, keys_accepted computed⟩
      · simp [same_key, left] at compared

private def KeyAt (spell : Nat → Sym) (key : Option Usize) (term : GTerm) : Prop :=
  ∀ {symbol}, key = some symbol → term = .sym (spell symbol.val)

private def Keyed (spell : Nat → Sym) (keys : family.ColumnKeys) (relation : PRel) : Prop :=
  ∀ point ∈ relation, KeyAt spell keys.left point.1 ∧ KeyAt spell keys.right point.2

private theorem common_left {spell : Nat → Sym} {left right : Option Usize} {term : GTerm}
    (known : KeyAt spell left term) : KeyAt spell (commonKey left right) term := by
  unfold commonKey
  split
  · exact known
  · simp [KeyAt]

private theorem common_right {spell : Nat → Sym} {left right : Option Usize} {term : GTerm}
    (known : KeyAt spell right term) : KeyAt spell (commonKey left right) term := by
  unfold commonKey
  split
  · rename_i equal
    rwa [equal]
  · simp [KeyAt]

private theorem preferred {spell : Nat → Sym} {left right : Option Usize} {term : GTerm}
    (knownLeft : KeyAt spell left term) (knownRight : KeyAt spell right term) :
    KeyAt spell (preferKey left right) term := by
  cases left with
  | none => exact knownRight
  | some _ => exact knownLeft

private def KeyedBefore (spell : Nat → Sym) (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {child entry}, child < index → entries.val[child]? = some entry →
    Keyed spell entry.keys (pairs spell entries.val child)

private theorem entry_keys {entries : Slice family.ClaimEntry} {index : Nat} {entry : family.ClaimEntry}
    {spell : Nat → Sym} (found : entries.val[index]? = some entry)
    (verified : NodeKeys entries entry.node entry.keys) (prior : KeyedBefore spell entries index) :
    Keyed spell entry.keys (pairs spell entries.val index) := by
  rcases entry with ⟨instruction, node, keys⟩
  rw [pairs, found]
  cases verified with
  | empty => simp [Keyed]
  | pair left right => simp [Keyed, KeyAt]
  | recurrence claim =>
    intro point known
    refine ⟨?_, by simp [KeyAt]⟩
    intro symbol reads
    obtain rfl := Option.some.inj reads
    exact known.1
  | @union left right a b l r =>
    by_cases before : left.val < index ∧ right.val < index
    · simp only [before]
      intro p mem
      rcases mem with lAt | rAt
      · obtain ⟨left, right⟩ := prior before.1 l p lAt
        exact ⟨common_left left, common_left right⟩
      · obtain ⟨left, right⟩ := prior before.2 r p rAt
        exact ⟨common_right left, common_right right⟩
    · simp [before, Keyed]
  | @meet left right a b l r =>
    by_cases before : left.val < index ∧ right.val < index
    · simp only [before]
      intro p mem
      obtain ⟨left, right⟩ := prior before.1 l p mem.1
      obtain ⟨left', right'⟩ := prior before.2 r p mem.2
      exact ⟨preferred left left', preferred right right'⟩
    · simp [before, Keyed]
  | @converse child a read =>
    by_cases before : child.val < index
    · simp only [before, ite_true]
      intro p mem
      obtain ⟨left, right⟩ := prior before read (p.2, p.1) mem
      exact ⟨right, left⟩
    · simp [before, Keyed]
  | @forward child a read =>
    by_cases before : child.val < index
    · simpa only [before, ite_true] using prior before read
    · simp [before, Keyed]
  | @join left right key a b l r _ =>
    by_cases before : left.val < index ∧ right.val < index
    · simp only [before]
      intro p mem
      exact ⟨(prior before.1 l _ mem.1).1, (prior before.2 r _ mem.2).2⟩
    · simp [before, Keyed]

private theorem keyed_join {spell : Nat → Sym} {key : Usize} {a b : PRel}
    {left right : family.ColumnKeys} (ha : Keyed spell left a) (hb : Keyed spell right b)
    (fixed : left.right = some key ∨ right.left = some key) :
    {p | (p.1, .sym (spell key.val)) ∈ a ∧ (.sym (spell key.val), p.2) ∈ b} = a.comp b := by
  ext p
  constructor
  · intro member
    exact ⟨.sym (spell key.val), member.1, member.2⟩
  · rintro ⟨middle, l, r⟩
    have atKey : middle = .sym (spell key.val) := by
      rcases fixed with leftKey | rightKey
      · exact (ha (p.1, middle) l).2 leftKey
      · exact (hb (middle, p.2) r).1 rightKey
    change (p.1, .sym (spell key.val)) ∈ a ∧ (.sym (spell key.val), p.2) ∈ b
    rw [← atKey]
    exact ⟨l, r⟩

private def AgreeBefore (tape : source.SourceTape) (raw : RawProgram) (spell : Nat → Sym)
    (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {prior entry expr}, prior < index → entries.val[prior]? = some entry →
    ExprAt tape entry.instruction expr → pairs spell entries.val prior = (sourceProgram raw).pairs (sourceRel expr)

private theorem entry_exact {input : machine.Input} {tape : source.SourceTape}
    {raw : RawProgram} {query expr : RawExpr} {spell : Nat → Sym}
    {entries : Slice family.ClaimEntry} {index : Usize} {node : family.FamilyNode}
    {instruction : Usize} {keys : family.ColumnKeys}
    (sourceAt : SourceAt raw query tape)
    (expressions : tape.expressions.val = input.instructions.val)
    (bodies : tape.bodies.val = input.bodies.val) (terms : tape.terms.val = input.terms.val)
    (names : ∀ {id : Usize} {text}, tape.symbols.val[id.val]? = some text → spell id.val = text)
    (found : entries.val[index.val]? = some ⟨instruction, node, keys⟩)
    (typed : ExprAt tape instruction expr)
    (checked : family.source_valid input entries index ⟨instruction, node, keys⟩ = .ok true)
    (metadata : NodeKeys entries node keys) (known : KeyedBefore spell entries index.val)
    (prior : AgreeBefore tape raw spell entries index.val) :
    pairs spell entries.val index.val = (sourceProgram raw).pairs (sourceRel expr) := by
  rw [pairs, found]
  simp only [family.source_valid, read_vec, bind_ok,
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
  | Alias id =>
    cases typed with
    | @call _ definition symbol spelling record named spelled =>
      simp only [record, ← bodies] at checked
      obtain ⟨bodyIndex, body, read, bodyAt, meaning⟩ :=
        DirectReference.source_call_body sourceAt (.call record named spelled) record
      rw [read] at checked
      obtain ⟨before, same⟩ := child bodyAt checked
      have unfoldCall : (sourceProgram raw).pairs (.call spelling) = (sourceProgram raw).pairs (sourceRel body) := by
        simp only [ProgramOf.pairs, ProgramOf.semAt, denoteAt]
        rw [ProgramOf.meaningAt_eq, meaning]
      simp [before, same, sourceRel, unfoldCall]
    | _ => simp_all
  | Join left right key =>
    cases typed with
    | seq record _ _ lhs rhs =>
      simp only [record] at checked
      obtain ⟨accepted, leftCheck, rightCheck⟩ := returnedBind checked
      cases accepted with
      | false => simp at rightCheck
      | true =>
        obtain ⟨l, sameLeft⟩ := child lhs leftCheck
        obtain ⟨r, sameRight⟩ := child rhs (by simpa using rightCheck)
        cases metadata with
        | join leftAt rightAt fixed =>
          have factored := keyed_join (known l leftAt) (known r rightAt) fixed
          simp only [l, r, and_self, ite_true]
          rw [factored, sameLeft, sameRight]
          rfl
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
    (prior : AgreeBefore tape raw spell entries index.val)
    (priorKeys : KeyedBefore spell entries index.val) (lastAt : LastEntry entries index.val last)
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
        obtain ⟨source, metadata⟩ := entry_receipts tested
        have keyed : KeyedBefore spell entries cursor.val := by
          intro prev value before atEntry
          by_cases earlier : prev < index.val
          · exact priorKeys earlier atEntry
          · have equal : prev = index.val := by omega
            subst prev
            have same := Option.some.inj (atEntry.symm.trans read)
            subst value
            exact entry_keys read metadata priorKeys
        have agrees : AgreeBefore tape raw spell entries cursor.val := by
          intro prev value expression before atEntry typed
          by_cases earlier : prev < index.val
          · exact prior earlier atEntry typed
          · have equal : prev = index.val := by omega
            subst prev
            have same := Option.some.inj (atEntry.symm.trans read)
            subst value
            cases entry
            exact entry_exact sourceAt expressions bodies terms names read typed source metadata priorKeys prior
        have endAt : LastEntry entries cursor.val (some entry.instruction) :=
          .inr ⟨index.val, entry, plusOne.symm, read, rfl⟩
        apply ih (entries.val.length - cursor.val) (by omega) cursor (some entry.instruction)
          (by omega) agrees keyed endAt ?_ rfl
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
      (Nat.zero_le _) (fun h => (Nat.not_lt_zero _ h).elim) (fun h => (Nat.not_lt_zero _ h).elim) (.inl ⟨rfl, rfl⟩) accepted

end RwLogVerified.FamilyCertificate
