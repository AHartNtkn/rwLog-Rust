import RwLogVerified.TableCertificate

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
def pairs (spell : Nat → Sym) (snapshot : Option table.TableClaim)
    (entries : List family.ClaimEntry) (index : Nat) : PRel :=
  match entries[index]? with
  | none => ∅
  | some entry =>
    match entry.node with
    | .Empty => ∅
    | .Pair left right => {(.sym (spell left.val), .sym (spell right.val))}
    | .Recurrence claim => recurrencePairs spell claim
    | .Table demand =>
      match snapshot with
      | some rows => TableCertificate.pairs spell rows demand
      | none => ∅
    | .Union left right =>
      if left.val < index ∧ right.val < index then
        pairs spell snapshot entries left.val ∪ pairs spell snapshot entries right.val
      else ∅
    | .Meet left right =>
      if left.val < index ∧ right.val < index then
        pairs spell snapshot entries left.val ∩ pairs spell snapshot entries right.val
      else ∅
    | .Converse child =>
      if child.val < index then (pairs spell snapshot entries child.val).inv else ∅
    | .Alias child =>
      if child.val < index then pairs spell snapshot entries child.val else ∅
    | .Join left right key =>
      if left.val < index ∧ right.val < index then
        {p | (p.1, .sym (spell key.val)) ∈ pairs spell snapshot entries left.val ∧
          (.sym (spell key.val), p.2) ∈ pairs spell snapshot entries right.val}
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
  | tabled (demand : Usize) : NodeKeys entries (.Table demand) ⟨none, none⟩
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
  | Table demand =>
    simp [family.column_keys] at checked
    subst keys
    exact .tabled demand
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

private theorem entry_receipts {scope : ground.Scope} {claim : family.FamilyClaim}
    {index : Usize} {entry : family.ClaimEntry}
    (validated : family.entry_valid scope claim index entry = .ok true) :
    family.source_valid scope claim index entry = .ok true ∧
      NodeKeys claim.entries.deref entry.node entry.keys ∧
      family.node_empty claim index entry.node = .ok entry.empty := by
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
      · by_cases right : entry.keys.right = keys.right
        · simp only [same_key, left, right, decide_true, bind_ok, ite_true] at compared
          obtain ⟨empty, tested, agrees⟩ := returnedBind compared
          have emptyAt : entry.empty = empty := by simpa using agrees
          have same : entry.keys = keys := by
            cases entryAt : entry.keys
            cases keys
            simpa [entryAt] using And.intro left right
          rw [← same] at computed
          exact ⟨source, keys_accepted computed, emptyAt.symm ▸ tested⟩
        · simp [same_key, left, right] at compared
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

private def KeyedBefore (spell : Nat → Sym) (snapshot : Option table.TableClaim)
    (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {child entry}, child < index → entries.val[child]? = some entry →
    Keyed spell entry.keys (pairs spell snapshot entries.val child)

private theorem entry_keys {entries : Slice family.ClaimEntry} {index : Nat} {entry : family.ClaimEntry}
    {spell : Nat → Sym} {snapshot : Option table.TableClaim} (found : entries.val[index]? = some entry)
    (verified : NodeKeys entries entry.node entry.keys) (prior : KeyedBefore spell snapshot entries index) :
    Keyed spell entry.keys (pairs spell snapshot entries.val index) := by
  rcases entry with ⟨instruction, node, keys, evidence⟩
  rw [pairs, found]
  cases verified with
  | empty => simp [Keyed]
  | tabled _ => simp [Keyed, KeyAt]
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

private def EmptyBefore (spell : Nat → Sym) (snapshot : Option table.TableClaim)
    (entries : List family.ClaimEntry) (limit : Nat) : Prop :=
  ∀ {index entry}, index < limit → entries[index]? = some entry →
    entry.empty = true → pairs spell snapshot entries index = ∅

private theorem empty_accepted {spell : Nat → Sym} {claim : family.FamilyClaim}
    {index : Usize} {entry : family.ClaimEntry}
    (prior : EmptyBefore spell claim.table claim.entries.val index.val)
    (stored : claim.entries.val[index.val]? = some entry)
    (checked : family.node_empty claim index entry.node = .ok true) :
    pairs spell claim.table claim.entries.val index.val = ∅ := by
  rw [pairs, stored]
  cases node : entry.node with
  | Empty => simp only [node]
  | Table demand =>
    cases held : claim.table with
    | none => simp only [node]
    | some snapshot =>
      simp only [family.node_empty, node, held, TableScan.rows_eval, bind_ok] at checked
      cases selected : TableScan.selected snapshot demand with
      | none => simp [selected] at checked
      | some rows =>
        have empty : rows.val = [] := by
          simpa [selected, core.slice.Slice.is_empty] using checked
        simp [node, TableCertificate.pairs, selected, TableCertificate.decodedRows, TableScan.Has, empty]
  | Alias child | Converse child =>
    by_cases earlier : child < index
    · simp only [family.node_empty, node, earlier, ite_true, read_vec, bind_ok] at checked
      cases childAt : claim.entries.val[child.val]? with
      | none => simp [childAt] at checked
      | some childEntry =>
        have childBefore : child.val < index.val := by scalar_tac
        have bit : childEntry.empty = true := by simpa [childAt] using checked
        have empty := prior childBefore childAt bit
        simp only [node, childBefore, ite_true, empty]
        all_goals rfl
    · simp [family.node_empty, node, earlier] at checked
  | _ => simp [family.node_empty, node] at checked

private theorem publication_size_at {claim : family.FamilyClaim} {id : Usize} {entry : family.ClaimEntry}
    (stored : claim.entries.val[id.val]? = some entry) :
    family.publication_size claim id = .ok (if entry.empty then 0#usize else 1#usize) := by
  cases bit : entry.empty <;> simp [family.publication_size, read_vec, stored, bit]

private theorem publication_size_checked {spell : Nat → Sym} {claim : family.FamilyClaim}
    (emptyBefore : EmptyBefore spell claim.table claim.entries.val claim.entries.val.length) (id : Usize) :
    ∃ size, family.publication_size claim id = .ok size ∧
      (size = 1#usize ∨ (size = 0#usize ∧ pairs spell claim.table claim.entries.val id.val = ∅)) := by
  cases stored : claim.entries.val[id.val]? with
  | none => exact ⟨1#usize, by simp [family.publication_size, read_vec, stored], .inl rfl⟩
  | some entry =>
    cases bit : entry.empty with
    | false => exact ⟨1#usize, by simp [publication_size_at stored, bit], .inl rfl⟩
    | true =>
      have inside := (List.getElem?_eq_some_iff.mp stored).choose
      exact ⟨0#usize, by simp [publication_size_at stored, bit], .inr ⟨rfl, emptyBefore inside stored bit⟩⟩

private theorem checked_empty_operand {claim : family.FamilyClaim} {index child left right : Usize}
    {instruction : source.Instruction}
    (operator : instruction = .And left right ∨ instruction = .Seq left right)
    (accepted : family.empty_operand claim index (some instruction) child = .ok true) :
    (family.covers claim.entries.deref index child left = .ok true ∨
      family.covers claim.entries.deref index child right = .ok true) ∧
    family.publication_size claim child = .ok 0#usize := by
  rcases operator with rfl | rfl <;> simp only [family.empty_operand] at accepted
  all_goals
    obtain ⟨first, onLeft, remaining⟩ := returnedBind accepted
    cases first with
    | true =>
      obtain ⟨size, measured, compared⟩ := returnedBind remaining
      have zero : size = 0#usize := by simpa using compared
      exact ⟨.inl onLeft, zero ▸ measured⟩
    | false =>
      obtain ⟨second, onRight, checked⟩ := returnedBind remaining
      cases second with
      | false => simp at checked
      | true =>
        obtain ⟨size, measured, compared⟩ := returnedBind checked
        have zero : size = 0#usize := by simpa using compared
        exact ⟨.inr onRight, zero ▸ measured⟩

private def AgreeBefore (tape : source.SourceTape) (raw : RawProgram) (spell : Nat → Sym)
    (snapshot : Option table.TableClaim) (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {prior entry expr}, prior < index → entries.val[prior]? = some entry →
    ExprAt tape entry.instruction expr → pairs spell snapshot entries.val prior = (sourceProgram raw).pairs (sourceRel expr)

private theorem entry_exact {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query expr : RawExpr} {spell : Nat → Sym}
    {entries : Slice family.ClaimEntry} {claim : family.FamilyClaim} {index : Usize} {node : family.FamilyNode}
    {instruction : Usize} {keys : family.ColumnKeys} {emptyFrom : Option Usize} {empty : Bool}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (entriesAt : claim.entries.deref = entries)
    (tableAt : ∀ snapshot, claim.table = some snapshot → table.check scope snapshot = .ok true)
    (found : entries.val[index.val]? = some ⟨instruction, node, keys, emptyFrom, empty⟩)
    (typed : ExprAt tape instruction expr)
    (checked : family.source_valid scope claim index ⟨instruction, node, keys, emptyFrom, empty⟩ = .ok true)
    (metadata : NodeKeys entries node keys) (known : KeyedBefore spell claim.table entries index.val)
    (knownEmpty : EmptyBefore spell claim.table claim.entries.val index.val)
    (prior : AgreeBefore tape raw spell claim.table entries index.val) :
    pairs spell claim.table entries.val index.val = (sourceProgram raw).pairs (sourceRel expr) := by
  rw [pairs, found]
  simp only [family.source_valid, read_vec, bind_ok, entriesAt, ← groundAt.expressions] at checked
  have child {id goal : Usize} {body : RawExpr} (atGoal : ExprAt tape goal body)
      (accepted : family.covers entries index id goal = .ok true) :
      id.val < index.val ∧ pairs spell claim.table entries.val id.val = (sourceProgram raw).pairs (sourceRel body) := by
    obtain ⟨before, entry, read, target⟩ := cover_accepted accepted
    exact ⟨before, prior before read (target ▸ atGoal)⟩
  cases node with
  | Empty =>
    cases evidence : emptyFrom with
    | none =>
      by_cases isZero : expr = .Zero
      · simp [isZero, sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt]
      · have pruned : ground.seed scope instruction = .ok .Empty := by
          cases typed <;> simp_all
          all_goals
            obtain ⟨candidate, tested, verified⟩ := returnedBind checked
            cases candidate <;> simp_all
        exact (GroundCertificate.empty_meaning groundAt typed pruned _).symm
    | some witness =>
      have emptyChild {goal : Usize} {body : RawExpr} (sourceBody : ExprAt tape goal body)
          (covers : family.covers claim.entries.deref index witness goal = .ok true)
          (size : family.publication_size claim witness = .ok 0#usize) :
          (sourceProgram raw).pairs (sourceRel body) = ∅ := by
        obtain ⟨earlier, childEntry, stored, _⟩ := cover_accepted covers
        rw [Runtime.Term.deref_list] at stored
        have bit : childEntry.empty = true := by
          cases actual : childEntry.empty with
          | true => rfl
          | false => simp [publication_size_at stored, actual] at size
        rw [entriesAt] at covers
        obtain ⟨_, same⟩ := child sourceBody covers
        rw [← same, ← entriesAt, Runtime.Term.deref_list]
        exact knownEmpty earlier stored bit
      cases typed with
      | zero => rfl
      | and record _ _ lhs rhs =>
        simp only [record, evidence] at checked
        obtain ⟨which, empty⟩ := checked_empty_operand (.inl rfl) checked
        change ∅ = (sourceProgram raw).pairs _ ∩ (sourceProgram raw).pairs _
        rcases which with left | right
        · rw [emptyChild lhs left empty, Set.empty_inter]
        · rw [emptyChild rhs right empty, Set.inter_empty]
      | seq record _ _ lhs rhs =>
        simp only [record, evidence] at checked
        obtain ⟨which, empty⟩ := checked_empty_operand (.inr rfl) checked
        change ∅ = ((sourceProgram raw).pairs _).comp ((sourceProgram raw).pairs _)
        rcases which with left | right
        · rw [emptyChild lhs left empty]
          ext point
          simp [PRel.comp]
        · rw [emptyChild rhs right empty]
          ext point
          simp [PRel.comp]
      | _ => simp_all [family.empty_operand]
  | Pair fromId toId =>
    obtain ⟨candidate, tested, verified⟩ := returnedBind checked
    cases candidate with
    | Unsupported | Empty => simp at verified
    | Pair a b =>
      by_cases first : fromId = a
      · have second : toId = b := by simpa [first] using verified
        subst a; subst b
        exact (GroundCertificate.pair_meaning groundAt typed tested _).symm
      · simp [first] at verified
  | Recurrence claim =>
    have matched := RecurrenceCertificate.check_accepted groundAt.expressions bodies groundAt.terms checked
    obtain ⟨zero, successor, z, s, same⟩ := matched.exact_pairs_at sourceAt typed
    simpa [recurrencePairs, groundAt.spells _ _ z, groundAt.spells _ _ s] using same.symm
  | Table address =>
    cases kept : claim.table with
    | none => simp [kept] at checked
    | some selectedTable =>
      simp only [kept] at checked
      split at checked
      · rename_i exactAddress
        subst address
        rw [TableScan.rows_eval, bind_ok] at checked
        have present : (TableScan.selected selectedTable instruction).isSome := by simpa using checked
        exact TableCertificate.exact_pairs sourceAt groundAt bodies typed
          (tableAt selectedTable kept) present
      · simp at checked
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

private theorem checked_loop {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (root : scope.input.root = tape.root) (claim : family.FamilyClaim)
    (tableAt : ∀ snapshot, claim.table = some snapshot → table.check scope snapshot = .ok true) (index : Usize)
    (last : Option Usize) (inside : index.val ≤ claim.entries.val.length)
    (prior : AgreeBefore tape raw spell claim.table claim.entries.deref index.val)
    (priorKeys : KeyedBefore spell claim.table claim.entries.deref index.val)
    (priorEmpty : EmptyBefore spell claim.table claim.entries.val index.val)
    (lastAt : LastEntry claim.entries.deref index.val last)
    (accepted : family.circuit_valid_loop scope.input.terms scope.input.instructions scope.input.guards scope.input.bodies
      scope.input.root scope.sorts claim.entries claim.table claim.entries index last = .ok true) :
    ∃ final, final + 1 = claim.entries.val.length ∧
      pairs spell claim.table claim.entries.val final = (sourceProgram raw).pairs (sourceRel query) ∧
      EmptyBefore spell claim.table claim.entries.val claim.entries.val.length := by
  generalize remaining : claim.entries.val.length - index.val = rank
  induction rank using Nat.strong_induction_on generalizing index last with
  | h rank ih =>
    unfold family.circuit_valid_loop at accepted
    rw [loop.eq_1] at accepted
    simp only [family.circuit_valid_loop.body, read_vec, bind_ok] at accepted
    cases read : claim.entries.val[index.val]? with
    | none =>
      have atEnd := List.getElem?_eq_none_iff.mp read
      rcases lastAt with ⟨_, rfl⟩ | ⟨prev, entry, next, recorded, rfl⟩
      · simp [read] at accepted
      · have foundRoot : entry.instruction = scope.input.root := by simpa [read] using accepted
        have exactPairs := prior (by omega : prev < index.val) recorded
          (by rw [foundRoot, root]; exact sourceAt.queryAt)
        rw [Runtime.Term.deref_list] at exactPairs
        have full : index.val = claim.entries.val.length := by omega
        exact ⟨prev, by omega, exactPairs, full ▸ priorEmpty⟩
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
        have existsEntry : index.val < claim.entries.val.length := by
          by_contra h
          rw [List.getElem?_eq_none_iff.mpr (by omega)] at read
          contradiction
        obtain ⟨source, metadata, emptiness⟩ := entry_receipts tested
        have keyed : KeyedBefore spell claim.table claim.entries.deref cursor.val := by
          intro prev value before atEntry
          by_cases earlier : prev < index.val
          · exact priorKeys earlier atEntry
          · have equal : prev = index.val := by omega
            subst prev
            rw [Runtime.Term.deref_list] at atEntry
            have same := Option.some.inj (atEntry.symm.trans read)
            subst value
            exact entry_keys (by rwa [Runtime.Term.deref_list]) metadata priorKeys
        have empty : EmptyBefore spell claim.table claim.entries.val cursor.val := by
          intro prev value before atEntry bit
          by_cases earlier : prev < index.val
          · exact priorEmpty earlier atEntry bit
          · have equal : prev = index.val := by omega
            subst prev
            have same := Option.some.inj (atEntry.symm.trans read)
            subst value
            exact empty_accepted priorEmpty read (bit ▸ emptiness)
        have agrees : AgreeBefore tape raw spell claim.table claim.entries.deref cursor.val := by
          intro prev value expression before atEntry typed
          by_cases earlier : prev < index.val
          · exact prior earlier atEntry typed
          · have equal : prev = index.val := by omega
            subst prev
            rw [Runtime.Term.deref_list] at atEntry
            have same := Option.some.inj (atEntry.symm.trans read)
            subst value
            cases entry
            exact entry_exact sourceAt groundAt bodies rfl tableAt
              (by rwa [Runtime.Term.deref_list]) typed source metadata priorKeys priorEmpty prior
        have endAt : LastEntry claim.entries.deref cursor.val (some entry.instruction) :=
          .inr ⟨index.val, entry, plusOne.symm, by rwa [Runtime.Term.deref_list], rfl⟩
        apply ih (claim.entries.val.length - cursor.val) (by omega) cursor (some entry.instruction)
          (by omega) agrees keyed empty endAt ?_ rfl
        simpa only [family.circuit_valid_loop, family.circuit_valid_loop.body, read_vec, bind_ok] using stepped

/-- The accepted last node is exact for the actual root, and every cached
zero-width entry denotes an empty relation. -/
theorem check_exact {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym} {claim : family.FamilyClaim}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (root : scope.input.root = tape.root)
    (accepted : family.check scope claim = .ok true) :
    ∃ final, final + 1 = claim.entries.val.length ∧
      pairs spell claim.table claim.entries.val final = (sourceProgram raw).pairs (sourceRel query) ∧
      ∀ id : Usize, ∃ size, family.publication_size claim id = .ok size ∧
        (size = 1#usize ∨ (size = 0#usize ∧ pairs spell claim.table claim.entries.val id.val = ∅)) := by
  unfold family.check at accepted
  have run (valid : ∀ snapshot, claim.table = some snapshot → table.check scope snapshot = .ok true)
      (accepted : family.circuit_valid scope claim = .ok true) :
      ∃ final, final + 1 = claim.entries.val.length ∧
        pairs spell claim.table claim.entries.val final = (sourceProgram raw).pairs (sourceRel query) ∧
        EmptyBefore spell claim.table claim.entries.val claim.entries.val.length := by
    unfold family.circuit_valid at accepted
    dsimp only at accepted
    split at accepted
    · simp at accepted
    · exact checked_loop sourceAt groundAt bodies root claim valid 0#usize none
        (Nat.zero_le _) (fun h => (Nat.not_lt_zero _ h).elim) (fun h => (Nat.not_lt_zero _ h).elim)
        (fun h => (Nat.not_lt_zero _ h).elim) (.inl ⟨rfl, rfl⟩) accepted
  have checkedCircuit : ∃ final, final + 1 = claim.entries.val.length ∧
      pairs spell claim.table claim.entries.val final = (sourceProgram raw).pairs (sourceRel query) ∧
      EmptyBefore spell claim.table claim.entries.val claim.entries.val.length := by
    cases held : claim.table with
    | none =>
      have checked := run (by intro snapshot seen; rw [held] at seen; cases seen) (by simpa [held] using accepted)
      simpa only [held] using checked
    | some snapshot =>
      simp only [held] at accepted
      obtain ⟨good, checked, rest⟩ := returnedBind accepted
      cases good with
      | false => simp at rest
      | true =>
        have circuit := run (by intro other seen; cases Option.some.inj (held.symm.trans seen); exact checked)
          (by simpa using rest)
        simpa only [held] using circuit
  obtain ⟨final, last, exactPairs, cached⟩ := checkedCircuit
  exact ⟨final, last, exactPairs, publication_size_checked cached⟩

end RwLogVerified.FamilyCertificate
