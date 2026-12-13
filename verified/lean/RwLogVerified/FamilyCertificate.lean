import RwLogVerified.TableCertificate
import RwLogVerified.TableCheck
import RwLogVerified.DirectReference.LeafRows

/-! Exactness of the concrete family circuit, checked against its source subdemands. -/
namespace RwLogVerified.FamilyCertificate

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (SourceAt ExprAt TermAt SpanAt RawProgram RawExpr TermRecord sourceRel sourceSpan
  returnedBind)
open DirectReference (sourceProgram)
open RwLog.Optimized.Recurrence (Summary tower)

def recurrencePairs (spell : Nat → Sym) (claim : recurrence.RecurrenceClaim) : PRel :=
  (Summary.mk 1).pairs ⟨spell claim.zero.val, spell claim.successor.val⟩

/-- A unary progression keeps its base as a source term handle and its
successor as an interned symbol. -/
def recurrenceAt (base : GTerm) (successor : Sym) : PRel :=
  {point | point.1 = base ∧ ∃ depth, point.2 = tower successor depth base}

theorem recurrenceAt_symbol (spell : Nat → Sym) (claim : recurrence.RecurrenceClaim) :
    recurrenceAt (.sym (spell claim.zero.val)) (spell claim.successor.val) = recurrencePairs spell claim := by
  rw [recurrencePairs, RwLog.Optimized.Recurrence.pairs_one]
  rfl

/-- A span entry retains the source patterns and every ordered guard. -/
def spanPairs (tape : source.SourceTape) (M : Interp) (instruction : Usize) : PRel :=
  {point | ∃ span, ExprAt tape instruction (.Span span) ∧ point ∈ (sourceSpan span).denAt M}

theorem span_pairs_exact (spell : Nat → Sym) {tape : source.SourceTape} {M : Interp}
    {instruction : Usize} {span : SourceCertificate.RawSpan}
    (typed : ExprAt tape instruction (.Span span)) : spanPairs tape M instruction = (sourceSpan span).denAt M := by
  ext point
  refine ⟨?_, fun member => ⟨span, typed, member⟩⟩
  rintro ⟨other, observed, member⟩
  rw [DirectReference.source_leaf_unique spell tape (alloc.vec.Vec.new Runtime.Term.Node).deref observed typed] at member
  exact member

/-- Each circuit link denotes the relation at one earlier entry. The checker
establishes that every link traversed by a published family is well founded. -/
def pairs (tape : source.SourceTape) (M : Interp) (spell : Nat → Sym) (decode : Nat → GTerm) (snapshot : Option table.TableClaim)
    (entries : List family.ClaimEntry) (index : Nat) : PRel :=
  match entries[index]? with
  | none => ∅
  | some entry =>
    match entry.node with
    | .Empty => ∅
    | .Pair left right => {(decode left.val, decode right.val)}
    | .Span instruction => spanPairs tape M instruction
    | .Recurrence claim zero => recurrenceAt (decode zero.val) (spell claim.successor.val)
    | .Table demand =>
      match snapshot with
      | some rows => TableCertificate.unbound_pairs spell M decode rows demand
      | none => ∅
    | .Union left right =>
      if left.val < index ∧ right.val < index then
        pairs tape M spell decode snapshot entries left.val ∪ pairs tape M spell decode snapshot entries right.val
      else ∅
    | .Meet left right =>
      if left.val < index ∧ right.val < index then
        pairs tape M spell decode snapshot entries left.val ∩ pairs tape M spell decode snapshot entries right.val
      else ∅
    | .Converse child =>
      if child.val < index then (pairs tape M spell decode snapshot entries child.val).inv else ∅
    | .Alias child =>
      if child.val < index then pairs tape M spell decode snapshot entries child.val else ∅
    | .Join left right key =>
      if left.val < index ∧ right.val < index then
        let lhs := pairs tape M spell decode snapshot entries left.val
        let rhs := pairs tape M spell decode snapshot entries right.val
        match key with
        | none => lhs.comp rhs
        | some key => {p | (p.1, decode key.val) ∈ lhs ∧ (decode key.val, p.2) ∈ rhs}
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

private theorem cover_both {entries : Slice family.ClaimEntry} {index left right lhs rhs : Usize}
    (checked : (do
      let first ← family.covers entries index left lhs
      if first then family.covers entries index right rhs else ok false) = .ok true) :
    family.covers entries index left lhs = .ok true ∧ family.covers entries index right rhs = .ok true := by
  obtain ⟨first, before, rest⟩ := returnedBind checked
  cases first with
  | false => simp at rest
  | true => exact ⟨before, by simpa using rest⟩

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

private def fixedColumn (flags : Slice Bool) (term : Usize) : Option Usize :=
  if flags.val[term.val]? = some true then some term else none

private theorem fixed_column_eval (flags : Slice Bool) (term : Usize) :
    family.fixed_column flags term = .ok (fixedColumn flags term) := by
  simp only [family.fixed_column, read_slice, bind_ok, fixedColumn]
  cases flags.val[term.val]? with
  | none => rfl
  | some bit => cases bit <;> rfl

private theorem fixed_column_sound {input : machine.Input} {term handle : Usize}
    (fixed : fixedColumn input.term_ground.deref term = some handle) :
    term = handle ∧ input.term_ground.val[term.val]? = some true := by
  by_cases flag : input.term_ground.val[term.val]? = some true
  · exact ⟨by simpa [fixedColumn, Runtime.Term.deref_list, flag] using fixed, flag⟩
  · simp [fixedColumn, Runtime.Term.deref_list, flag] at fixed

/-- The checked key evidence is shared by circuit composition and by the
upper-bound facts issued to subsequent demands. -/
private inductive NodeKeys (input : machine.Input) (entries : Slice family.ClaimEntry) : family.FamilyNode → family.ColumnKeys → Prop where
  | empty : NodeKeys input entries .Empty ⟨none, none⟩
  | tabled (demand : Usize) : NodeKeys input entries (.Table demand) ⟨none, none⟩
  | pair (left right : Usize) : NodeKeys input entries (.Pair left right) ⟨some left, some right⟩
  | span {instruction left right : Usize} {window : source.Window}
      (read : input.instructions.val[instruction.val]? = some (.Span left right window)) :
      NodeKeys input entries (.Span instruction)
        ⟨fixedColumn input.term_ground.deref left, fixedColumn input.term_ground.deref right⟩
  | recurrence (claim : recurrence.RecurrenceClaim) (zero : Usize) :
      NodeKeys input entries (.Recurrence claim zero) ⟨some zero, none⟩
  | union {left right : Usize} {a b : family.ClaimEntry}
      (l : entries.val[left.val]? = some a) (r : entries.val[right.val]? = some b) :
      NodeKeys input entries (.Union left right) ⟨commonKey a.keys.left b.keys.left, commonKey a.keys.right b.keys.right⟩
  | meet {left right : Usize} {a b : family.ClaimEntry}
      (l : entries.val[left.val]? = some a) (r : entries.val[right.val]? = some b) :
      NodeKeys input entries (.Meet left right) ⟨preferKey a.keys.left b.keys.left, preferKey a.keys.right b.keys.right⟩
  | converse {child : Usize} {a : family.ClaimEntry} (read : entries.val[child.val]? = some a) :
      NodeKeys input entries (.Converse child) ⟨a.keys.right, a.keys.left⟩
  | forward {child : Usize} {a : family.ClaimEntry} (read : entries.val[child.val]? = some a) :
      NodeKeys input entries (.Alias child) a.keys
  | join {left right : Usize} {key : Option Usize} {a b : family.ClaimEntry}
      (l : entries.val[left.val]? = some a) (r : entries.val[right.val]? = some b)
      (fixed : ∀ middle, key = some middle → a.keys.right = some middle ∨ b.keys.left = some middle) :
      NodeKeys input entries (.Join left right key) ⟨a.keys.left, b.keys.right⟩

private theorem keys_accepted {input : machine.Input} {entries : Slice family.ClaimEntry} {node : family.FamilyNode}
    {keys : family.ColumnKeys} (checked : family.column_keys input entries node = .ok (some keys)) :
    NodeKeys input entries node keys := by
  cases node with
  | Empty =>
    simp [family.column_keys] at checked
    subst keys
    exact .empty
  | Pair left right =>
    simp [family.column_keys] at checked
    subst keys
    exact .pair left right
  | Span instruction =>
    simp only [family.column_keys, read_vec, bind_ok] at checked
    cases read : input.instructions.val[instruction.val]? with
    | none => simp [read] at checked
    | some actual =>
      cases actual with
      | Span left right window =>
        simp [read, fixed_column_eval, bind_ok] at checked
        subst keys
        exact .span read
      | Zero | Or _ _ | And _ _ | Seq _ _ | Conv _ | Call _ => simp [read] at checked
  | Recurrence claim zero =>
    simp [family.column_keys] at checked
    subst keys
    exact .recurrence claim zero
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
        cases key with
        | none =>
          simp [family.column_keys, read_slice, l, r] at checked
          subst keys
          exact .join l r (by simp)
        | some key =>
          by_cases bound : a.keys.right = some key
          · simp [family.column_keys, read_slice, l, r, same_key, bound] at checked
            subst keys
            exact .join l r (fun _ same => .inl (Option.some.inj same ▸ bound))
          · by_cases second : b.keys.left = some key
            · simp [family.column_keys, read_slice, l, r, same_key, second] at checked
              subst keys
              exact .join l r (fun _ same => .inr (Option.some.inj same ▸ second))
            · simp [family.column_keys, read_slice, l, r, same_key, bound, second] at checked

private theorem entry_receipts {scope : ground.Scope} {claim : family.FamilyClaim}
    {index : Usize} {entry : family.ClaimEntry}
    (validated : family.entry_valid scope claim index entry = .ok true) :
    family.source_valid scope claim index entry = .ok true ∧
      NodeKeys scope.input claim.entries.deref entry.node entry.keys ∧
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

private theorem span_instruction {scope : ground.Scope} {claim : family.FamilyClaim}
    {index address : Usize} {entry : family.ClaimEntry} (node : entry.node = .Span address)
    (checked : family.source_valid scope claim index entry = .ok true) :
    address = entry.instruction ∧ ∃ left right window,
      scope.input.instructions.val[address.val]? = some (.Span left right window) := by
  simp only [family.source_valid, read_vec, bind_ok, node] at checked
  cases read : scope.input.instructions.val[entry.instruction.val]? with
  | none => simp [read] at checked
  | some source =>
    cases source with
    | Span left right window =>
      have same : address = entry.instruction := by simpa [read] using checked
      exact ⟨same, left, right, window, same.symm ▸ read⟩
    | Zero | Or _ _ | And _ _ | Seq _ _ | Conv _ | Call _ => simp [read] at checked

private theorem pair_seed {scope : ground.Scope} {claim : family.FamilyClaim} {index left right : Usize}
    {entry : family.ClaimEntry} (node : entry.node = .Pair left right)
    (checked : family.source_valid scope claim index entry = .ok true) :
    ground.seed scope entry.instruction = .ok (.Pair left right) := by
  simp only [family.source_valid, read_vec, bind_ok, node] at checked
  obtain ⟨candidate, tested, verified⟩ := returnedBind checked
  cases candidate with
  | Unsupported | Empty => simp at verified
  | Pair a b =>
    by_cases first : left = a
    · have second : right = b := by simpa [first] using verified
      simpa only [first, second] using tested
    · simp [first] at verified

private theorem recurrence_source {scope : ground.Scope} {claim : family.FamilyClaim}
    {index zero : Usize} {entry : family.ClaimEntry} {summary : recurrence.RecurrenceClaim}
    (node : entry.node = .Recurrence summary zero)
    (checked : family.source_valid scope claim index entry = .ok true) :
    ground.symbol scope.input zero = .ok (some summary.zero) ∧
      recurrence.check scope.input entry.instruction summary = .ok true := by
  simp only [family.source_valid, read_vec, bind_ok, node] at checked
  obtain ⟨found, read, checked⟩ := returnedBind checked
  cases found with
  | none => simp at checked
  | some symbol =>
    by_cases same : symbol = summary.zero
    · exact ⟨by simpa only [same] using read, by simpa only [same, ite_true] using checked⟩
    · simp [same] at checked

private theorem symbol_record {input : machine.Input} {position id : Usize}
    (checked : ground.symbol input position = .ok (some id)) :
    input.terms.val[position.val]? = some (1#u8, id, 0#usize) := by
  simp only [ground.symbol, read_vec, bind_ok] at checked
  cases found : input.terms.val[position.val]? with
  | none => simp [found] at checked
  | some actual =>
    obtain ⟨tag, symbol, rest⟩ := actual
    simp only [found] at checked
    by_cases tagAt : tag = 1#u8 <;> by_cases empty : rest = 0#usize <;>
      simp_all [source.SYMBOL]

private theorem recurrence_ground {tape : source.SourceTape} {scope : ground.Scope} {S : Sorts}
    {spell : Nat → Sym} {decode : Nat → GTerm} {zero symbol : Usize}
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode S)
    (checked : ground.symbol scope.input zero = .ok (some symbol)) :
    scope.input.term_ground.val[zero.val]? = some true ∧ decode zero.val = .sym (spell symbol.val) := by
  have read : SourceIndex.GroundAt scope.input.terms.val spell zero.val (.sym (spell symbol.val)) :=
    .sym (symbol_record checked)
  have exactKey := groundAt.key_at _ _ read
  exact ⟨(groundAt.keys zero.val).mpr (exactKey.symm ▸ read), exactKey⟩

private def ChildrenEarlier (index : Usize) : family.FamilyNode → Prop
  | .Union left right | .Meet left right | .Join left right _ => left.val < index.val ∧ right.val < index.val
  | .Converse child | .Alias child => child.val < index.val
  | _ => True

/-- An entry reference traversed by the native circuit evaluator. -/
def CircuitChild (child : Usize) : family.FamilyNode → Prop
  | .Union left right | .Meet left right | .Join left right _ => child = left ∨ child = right
  | .Converse operand | .Alias operand => child = operand
  | _ => False

private theorem source_children {scope : ground.Scope} {claim : family.FamilyClaim} {index : Usize}
    {entry : family.ClaimEntry} (checked : family.source_valid scope claim index entry = .ok true) :
    ChildrenEarlier index entry.node := by
  have both {left right lhs rhs : Usize}
      (checked : (do
        let first ← family.covers claim.entries.deref index left lhs
        if first then family.covers claim.entries.deref index right rhs else ok false) = .ok true) :
      left.val < index.val ∧ right.val < index.val := by
    obtain ⟨first, second⟩ := cover_both checked
    exact ⟨(cover_accepted first).1, (cover_accepted second).1⟩
  cases node : entry.node with
  | Union left right | Meet left right | Join left right _ =>
    simp only [family.source_valid, read_vec, bind_ok, node] at checked
    cases found : scope.input.instructions.val[entry.instruction.val]? with
    | none => simp [found] at checked
    | some instruction =>
      cases instruction <;> simp only [found] at checked
      all_goals first | exact both checked | simp at checked
  | Converse child =>
    simp only [family.source_valid, read_vec, bind_ok, node] at checked
    cases found : scope.input.instructions.val[entry.instruction.val]? with
    | none => simp [found] at checked
    | some instruction =>
      cases instruction <;> simp only [found] at checked
      all_goals first | exact (cover_accepted checked).1 | simp at checked
  | Alias child =>
    simp only [family.source_valid, read_vec, bind_ok, node] at checked
    cases found : scope.input.instructions.val[entry.instruction.val]? with
    | none => simp [found] at checked
    | some instruction =>
      cases instruction with
      | Call definition =>
        simp only [found] at checked
        cases body : scope.input.bodies.val[definition.val]? with
        | none => simp [body] at checked
        | some address => exact (cover_accepted (by simpa only [body] using checked)).1
      | _ => simp [found] at checked
  | _ => trivial

def KeyAt (decode : Nat → GTerm) (key : Option Usize) (term : GTerm) : Prop :=
  ∀ {handle}, key = some handle → term = decode handle.val

def Keyed (decode : Nat → GTerm) (keys : family.ColumnKeys) (relation : PRel) : Prop :=
  ∀ point ∈ relation, KeyAt decode keys.left point.1 ∧ KeyAt decode keys.right point.2

private theorem common_left {decode : Nat → GTerm} {left right : Option Usize} {term : GTerm}
    (known : KeyAt decode left term) : KeyAt decode (commonKey left right) term := by
  unfold commonKey
  split
  · exact known
  · simp [KeyAt]

private theorem common_right {decode : Nat → GTerm} {left right : Option Usize} {term : GTerm}
    (known : KeyAt decode right term) : KeyAt decode (commonKey left right) term := by
  unfold commonKey
  split
  · rename_i equal
    rwa [equal]
  · simp [KeyAt]

private theorem preferred {decode : Nat → GTerm} {left right : Option Usize} {term : GTerm}
    (knownLeft : KeyAt decode left term) (knownRight : KeyAt decode right term) :
    KeyAt decode (preferKey left right) term := by
  cases left with
  | none => exact knownRight
  | some _ => exact knownLeft

private def KeyedBefore (tape : source.SourceTape) (M : Interp)
    (spell : Nat → Sym) (decode : Nat → GTerm) (snapshot : Option table.TableClaim)
    (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {child entry}, child < index → entries.val[child]? = some entry →
    Keyed decode entry.keys (pairs tape M spell decode snapshot entries.val child)

private theorem entry_keys {scope : ground.Scope} {tape : source.SourceTape} {S : Sorts}
    {entries : Slice family.ClaimEntry} {index : Nat} {entry : family.ClaimEntry}
    {spell : Nat → Sym} {decode : Nat → GTerm} {snapshot : Option table.TableClaim} (found : entries.val[index]? = some entry)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode S)
    (verified : NodeKeys scope.input entries entry.node entry.keys)
    (prior : KeyedBefore tape S.interp spell decode snapshot entries index) :
    Keyed decode entry.keys (pairs tape S.interp spell decode snapshot entries.val index) := by
  rcases entry with ⟨instruction, node, keys, evidence⟩
  rw [pairs, found]
  cases verified with
  | empty => simp [Keyed]
  | tabled _ => simp [Keyed, KeyAt]
  | pair left right => simp [Keyed, KeyAt]
  | span read =>
    have endpoint {id : Usize} {raw : SourceCertificate.RawTerm} {term : GTerm}
        (typed : TermAt tape.symbols tape.terms id raw) (σ : Nat → GTerm)
        (meaning : term = (SourceCertificate.rawPattern raw).bind σ) :
        KeyAt decode (fixedColumn scope.input.term_ground.deref id) term := by
      intro handle held
      obtain ⟨rfl, groundFlag⟩ := fixed_column_sound held
      exact meaning.trans (GroundCertificate.ground_pattern groundAt.spells typed
        (groundAt.terms.symm ▸ (groundAt.keys _).mp groundFlag) σ)
    rintro point ⟨raw, sourceAt, σ, left, right, _⟩
    cases sourceAt with
    | span stored shape =>
      have same := Option.some.inj (read.symm.trans (groundAt.expressions ▸ stored))
      cases same
      exact ⟨endpoint shape.lhs σ left, endpoint shape.rhs σ right⟩
  | recurrence _ _ =>
    intro point known
    refine ⟨?_, by simp [KeyAt]⟩
    intro handle reads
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
      cases key with
      | none =>
        obtain ⟨_, first, second⟩ := mem
        exact ⟨(prior before.1 l _ first).1, (prior before.2 r _ second).2⟩
      | some key => exact ⟨(prior before.1 l _ mem.1).1, (prior before.2 r _ mem.2).2⟩
    · simp [before, Keyed]

private theorem keyed_join {decode : Nat → GTerm} {key : Usize} {a b : PRel}
    {left right : family.ColumnKeys} (ha : Keyed decode left a) (hb : Keyed decode right b)
    (fixed : left.right = some key ∨ right.left = some key) :
    {p | (p.1, decode key.val) ∈ a ∧ (decode key.val, p.2) ∈ b} = a.comp b := by
  ext p
  constructor
  · intro member
    exact ⟨decode key.val, member.1, member.2⟩
  · rintro ⟨middle, l, r⟩
    have atKey : middle = decode key.val := by
      rcases fixed with leftKey | rightKey
      · exact (ha (p.1, middle) l).2 leftKey
      · exact (hb (middle, p.2) r).1 rightKey
    change (p.1, decode key.val) ∈ a ∧ (decode key.val, p.2) ∈ b
    rw [← atKey]
    exact ⟨l, r⟩

private def EmptyBefore (tape : source.SourceTape) (M : Interp)
    (spell : Nat → Sym) (decode : Nat → GTerm) (snapshot : Option table.TableClaim)
    (entries : List family.ClaimEntry) (limit : Nat) : Prop :=
  ∀ {index entry}, index < limit → entries[index]? = some entry →
    entry.empty = true → pairs tape M spell decode snapshot entries index = ∅

private theorem empty_accepted {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    {index : Usize} {entry : family.ClaimEntry}
    (prior : EmptyBefore tape M spell decode claim.table claim.entries.val index.val)
    (stored : claim.entries.val[index.val]? = some entry)
    (checked : family.node_empty claim index entry.node = .ok true) :
    pairs tape M spell decode claim.table claim.entries.val index.val = ∅ := by
  rw [pairs, stored]
  cases node : entry.node with
  | Empty => simp only [node]
  | Table demand =>
    cases held : claim.table with
    | none => simp only [node]
    | some snapshot =>
      simp only [family.node_empty, node, held, TableScan.rows_eval, bind_ok] at checked
      cases selected : TableScan.selected snapshot (TableScan.unbound demand) with
      | none => simp [selected] at checked
      | some rows =>
        have empty : rows.val = [] := by
          simpa [selected, core.slice.Slice.is_empty] using checked
        simp [node, TableCertificate.unbound_pairs, TableCertificate.pairs, selected,
          TableCertificate.relationRows, TableScan.HasValue, empty]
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

private theorem publication_size_checked {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    (emptyBefore : EmptyBefore tape M spell decode claim.table claim.entries.val claim.entries.val.length) (id : Usize) :
    ∃ size, family.publication_size claim id = .ok size ∧
      (size = 1#usize ∨ (size = 0#usize ∧ pairs tape M spell decode claim.table claim.entries.val id.val = ∅)) := by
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
    (decode : Nat → GTerm)
    (snapshot : Option table.TableClaim) (entries : Slice family.ClaimEntry) (index : Nat) : Prop :=
  ∀ {prior entry expr}, prior < index → entries.val[prior]? = some entry →
    ExprAt tape entry.instruction expr → pairs tape (sourceProgram raw).sorts.interp spell decode snapshot entries.val prior = (sourceProgram raw).pairs (sourceRel expr)

private theorem entry_exact {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query expr : RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm}
    {entries : Slice family.ClaimEntry} {claim : family.FamilyClaim} {index : Usize} {node : family.FamilyNode}
    {instruction : Usize} {keys : family.ColumnKeys} {emptyFrom : Option Usize} {empty : Bool}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (entriesAt : claim.entries.deref = entries)
    (tableAt : ∀ snapshot, claim.table = some snapshot → TableScan.Accepted scope snapshot)
    (found : entries.val[index.val]? = some ⟨instruction, node, keys, emptyFrom, empty⟩)
    (typed : ExprAt tape instruction expr)
    (checked : family.source_valid scope claim index ⟨instruction, node, keys, emptyFrom, empty⟩ = .ok true)
    (metadata : NodeKeys scope.input entries node keys) (known : KeyedBefore tape (sourceProgram raw).sorts.interp spell decode claim.table entries index.val)
    (knownEmpty : EmptyBefore tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val index.val)
    (prior : AgreeBefore tape raw spell decode claim.table entries index.val) :
    pairs tape (sourceProgram raw).sorts.interp spell decode claim.table entries.val index.val = (sourceProgram raw).pairs (sourceRel expr) := by
  have sourceReady := checked
  rw [pairs, found]
  simp only [family.source_valid, read_vec, bind_ok, entriesAt, ← groundAt.expressions] at checked
  have child {id goal : Usize} {body : RawExpr} (atGoal : ExprAt tape goal body)
      (accepted : family.covers entries index id goal = .ok true) :
      id.val < index.val ∧ pairs tape (sourceProgram raw).sorts.interp spell decode claim.table entries.val id.val = (sourceProgram raw).pairs (sourceRel body) := by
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
    exact (GroundCertificate.pair_meaning groundAt typed (pair_seed rfl sourceReady) _).symm
  | Span address =>
    obtain ⟨same, _, _, _, recorded⟩ := span_instruction rfl sourceReady
    change address = instruction at same
    subst address
    rw [← groundAt.expressions] at recorded
    cases typed with
    | span spanRead shape => exact span_pairs_exact spell (.span spanRead shape)
    | _ => simp_all
  | Recurrence claim zeroTerm =>
    obtain ⟨zeroAt, checkedRecurrence⟩ := recurrence_source rfl sourceReady
    have matched := RecurrenceCertificate.check_accepted groundAt.expressions bodies groundAt.terms checkedRecurrence
    obtain ⟨zero, successor, z, s, same⟩ := matched.exact_pairs_at sourceAt typed
    change recurrenceAt (decode zeroTerm.val) (spell claim.successor.val) = _
    rw [(recurrence_ground groundAt zeroAt).2, recurrenceAt_symbol]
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
        have present : (TableScan.selected selectedTable (TableScan.unbound instruction)).isSome := by simpa using checked
        exact TableCertificate.exact_unbound_pairs sourceAt groundAt automaton bodies typed
          (tableAt selectedTable kept) present
      · simp at checked
  | Union left right =>
    cases typed with
    | or record _ _ lhs rhs =>
      simp only [record] at checked
      obtain ⟨leftCheck, rightCheck⟩ := cover_both checked
      obtain ⟨l, sameLeft⟩ := child lhs leftCheck
      obtain ⟨r, sameRight⟩ := child rhs rightCheck
      simp [l, r, sameLeft, sameRight, sourceRel, ProgramOf.pairs, ProgramOf.semAt, denoteAt]
    | _ => simp_all
  | Meet left right =>
    cases typed with
    | and record _ _ lhs rhs =>
      simp only [record] at checked
      obtain ⟨leftCheck, rightCheck⟩ := cover_both checked
      obtain ⟨l, sameLeft⟩ := child lhs leftCheck
      obtain ⟨r, sameRight⟩ := child rhs rightCheck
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
      obtain ⟨leftCheck, rightCheck⟩ := cover_both checked
      obtain ⟨l, sameLeft⟩ := child lhs leftCheck
      obtain ⟨r, sameRight⟩ := child rhs rightCheck
      cases metadata with
      | join leftAt rightAt fixed =>
        simp only [l, r, and_self, ite_true]
        cases key with
        | none => rw [sameLeft, sameRight]; rfl
        | some key =>
          have factored := keyed_join (known l leftAt) (known r rightAt) (fixed key rfl)
          dsimp only
          rw [factored, sameLeft, sameRight]
          rfl
    | _ => simp_all

private def TableChecked (scope : ground.Scope) (claim : family.FamilyClaim) : Prop :=
  ∀ {snapshot}, claim.table = some snapshot → TableScan.Accepted scope snapshot

private def EntriesChecked (scope : ground.Scope) (claim : family.FamilyClaim) (limit : Nat) : Prop :=
  ∀ {index : Usize} {entry}, index.val < limit → claim.entries.val[index.val]? = some entry →
    family.entry_valid scope claim index entry = .ok true

private abbrev Fits (scope : ground.Scope) (claim : family.FamilyClaim) : Prop :=
  claim.entries.val.length ≤ scope.input.instructions.val.length

private def LastRoot (scope : ground.Scope) (claim : family.FamilyClaim) : Prop :=
  ∃ (index : Usize) (entry : family.ClaimEntry), index.val + 1 = claim.entries.val.length ∧
    claim.entries.val[index.val]? = some entry ∧ entry.instruction = scope.input.root ∧ Fits scope claim

/-- Checks that have already succeeded for a fixed source and immutable claim. -/
def CheckedPrefix (scope : ground.Scope) (claim : family.FamilyClaim) : family.CheckState → Prop
  | .Table | .Rejected => True
  | .TableProgress state => 0 < claim.entries.val.length ∧ Fits scope claim ∧
      ∃ snapshot, claim.table = some snapshot ∧ TableCheck.At scope snapshot state
  | .Entries index => index.val < claim.entries.val.length ∧ TableChecked scope claim ∧
      EntriesChecked scope claim index.val ∧ Fits scope claim
  | .Accepted => TableChecked scope claim ∧ EntriesChecked scope claim claim.entries.val.length ∧
      LastRoot scope claim

def eraseFacts (claim : family.FamilyClaim) : family.FamilyClaim :=
  { claim with table := claim.table.map TableScan.eraseFacts }

private theorem entry_valid_eraseFacts (scope : ground.Scope) (claim : family.FamilyClaim)
    (index : Usize) (entry : family.ClaimEntry) :
    family.entry_valid scope (eraseFacts claim) index entry =
      family.entry_valid scope claim index entry := by
  obtain ⟨_, table, _⟩ := claim
  cases table <;> rfl

theorem accepted_eraseFacts {scope : ground.Scope} {claim : family.FamilyClaim}
    (accepted : CheckedPrefix scope claim .Accepted) :
    CheckedPrefix scope (eraseFacts claim) .Accepted := by
  refine ⟨?_, ?_, accepted.2.2⟩
  · intro snapshot held
    cases present : claim.table with
    | none => simp [eraseFacts, present] at held
    | some original =>
      have same : TableScan.eraseFacts original = snapshot := by
        simpa [eraseFacts, present] using held
      exact same ▸ (accepted.1 present).eraseFacts
  · intro index entry inside found
    rw [entry_valid_eraseFacts]
    exact accepted.2.1 inside found

theorem checked_table {scope : ground.Scope} {claim : family.FamilyClaim} {snapshot : table.TableClaim}
    (accepted : CheckedPrefix scope claim .Accepted) (held : claim.table = some snapshot) :
    TableScan.Accepted scope snapshot := accepted.1 held

theorem checked_size {scope : ground.Scope} {claim : family.FamilyClaim}
    (accepted : CheckedPrefix scope claim .Accepted) :
    claim.entries.val.length ≤ scope.input.instructions.val.length := by
  obtain ⟨_, _, _, _, _, bounded⟩ := accepted.2.2
  exact bounded

private theorem checked_source_entry {scope : ground.Scope} {claim : family.FamilyClaim}
    {id : Usize} {entry : family.ClaimEntry} (accepted : CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry) :
    family.entry_valid scope claim id entry = .ok true :=
  accepted.2.1 (List.getElem?_eq_some_iff.mp found).choose found

/-- The final entry of an accepted circuit has the source typing of the root. -/
theorem checked_root_typed {scope : ground.Scope} {claim : family.FamilyClaim}
    {tape : source.SourceTape} {raw : RawProgram} {query : RawExpr}
    (sourceAt : SourceAt raw query tape) (root : scope.input.root = tape.root)
    (accepted : CheckedPrefix scope claim .Accepted) :
    ∃ (id : Usize) (entry : family.ClaimEntry), id.val + 1 = claim.entries.val.length ∧
      claim.entries.val[id.val]? = some entry ∧ ExprAt tape entry.instruction query := by
  obtain ⟨_, _, id, entry, last, read, instruction, _⟩ := accepted
  exact ⟨id, entry, last, read, by rw [instruction, root]; exact sourceAt.queryAt⟩

/-- Native links from a typed family entry reach earlier entries with the
typing of their actual source operand or called body. -/
theorem checked_child_typed {scope : ground.Scope} {claim : family.FamilyClaim}
    {tape : source.SourceTape} {raw : RawProgram} {query expr : RawExpr}
    {id child : Usize} {entry : family.ClaimEntry}
    (sourceAt : SourceAt raw query tape)
    (expressions : tape.expressions.val = scope.input.instructions.val)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (accepted : CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry)
    (typed : ExprAt tape entry.instruction expr) (linked : CircuitChild child entry.node) :
    child.val < id.val ∧ ∃ next body,
      claim.entries.val[child.val]? = some next ∧ ExprAt tape next.instruction body := by
  have receipt {pc position : Usize} {body : RawExpr} (atBody : ExprAt tape pc body)
      (covered : family.covers claim.entries.deref id position pc = .ok true) :
      position.val < id.val ∧ ∃ next body,
        claim.entries.val[position.val]? = some next ∧ ExprAt tape next.instruction body := by
    obtain ⟨before, next, stored, key⟩ := cover_accepted covered
    rw [Runtime.Term.deref_list] at stored
    exact ⟨before, next, body, stored, key ▸ atBody⟩
  have binary {left right lhs rhs : Usize} {l r : RawExpr}
      (leftAt : ExprAt tape lhs l) (rightAt : ExprAt tape rhs r)
      (linked : child = left ∨ child = right)
      (covered : (do
        let first ← family.covers claim.entries.deref id left lhs
        if first then family.covers claim.entries.deref id right rhs else ok false) = .ok true) :
      child.val < id.val ∧ ∃ next body,
        claim.entries.val[child.val]? = some next ∧ ExprAt tape next.instruction body := by
    obtain ⟨leftChecked, rightChecked⟩ := cover_both covered
    rcases linked with rfl | rfl
    · exact receipt leftAt leftChecked
    · exact receipt rightAt rightChecked
  have checked := (entry_receipts (checked_source_entry accepted found)).1
  rcases entry with ⟨instruction, node, keys, emptyFrom, empty⟩
  simp only [family.source_valid, read_vec, bind_ok, ← expressions] at checked
  cases node with
  | Union left right =>
    cases typed with
    | or record _ _ lhs rhs =>
      simp only [record] at checked
      exact binary lhs rhs linked checked
    | zero record | span record _ | and record _ _ _ _
    | seq record _ _ _ _ | conv record _ _ | call record _ _ => simp [record] at checked
  | Meet left right =>
    cases typed with
    | and record _ _ lhs rhs =>
      simp only [record] at checked
      exact binary lhs rhs linked checked
    | zero record | span record _ | or record _ _ _ _
    | seq record _ _ _ _ | conv record _ _ | call record _ _ => simp [record] at checked
  | Join left right _ =>
    cases typed with
    | seq record _ _ lhs rhs =>
      simp only [record] at checked
      exact binary lhs rhs linked checked
    | zero record | span record _ | or record _ _ _ _
    | and record _ _ _ _ | conv record _ _ | call record _ _ => simp [record] at checked
  | Converse operand =>
    obtain rfl : child = operand := linked
    cases typed with
    | conv record _ body =>
      simp only [record] at checked
      exact receipt body checked
    | zero record | span record _ | or record _ _ _ _
    | and record _ _ _ _ | seq record _ _ _ _ | call record _ _ => simp [record] at checked
  | Alias operand =>
    obtain rfl : child = operand := linked
    cases typed with
    | @call _ definition symbol spelling record named spelled =>
      simp only [record, ← bodies] at checked
      obtain ⟨_, _, _, stored, bodyAt⟩ :=
        sourceAt.resolve_call (.call record named spelled) record
      rw [stored] at checked
      exact receipt bodyAt checked
    | zero record | span record _ | or record _ _ _ _
    | and record _ _ _ _ | seq record _ _ _ _ | conv record _ _ => simp [record] at checked
  | Empty | Pair _ _ | Span _ | Recurrence _ _ | Table _ => exact False.elim linked

theorem pair_ground {scope : ground.Scope} {claim : family.FamilyClaim} {id left right : Usize}
    {entry : family.ClaimEntry} (accepted : CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Pair left right) :
    scope.input.term_ground.val[left.val]? = some true ∧ scope.input.term_ground.val[right.val]? = some true :=
  GroundCertificate.pair_flags (pair_seed node (entry_receipts (checked_source_entry accepted found)).1)

theorem table_source {scope : ground.Scope} {claim : family.FamilyClaim} {id demand : Usize}
    {entry : family.ClaimEntry} (accepted : CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Table demand) :
    ∃ snapshot rows, claim.table = some snapshot ∧ table.rows snapshot demand = .ok (some rows) := by
  have checked := (entry_receipts (checked_source_entry accepted found)).1
  simp only [family.source_valid, node, read_vec, bind_ok] at checked
  cases held : claim.table with
  | none => simp [held] at checked
  | some snapshot =>
    simp only [held] at checked
    split at checked
    · rw [TableScan.rows_eval, bind_ok] at checked
      cases stored : TableScan.selected snapshot (TableScan.unbound demand) with
      | none => simp [stored] at checked
      | some rows => exact ⟨snapshot, rows, rfl,
          (TableScan.rows_eval _ _).trans (congrArg Result.ok stored)⟩
    · simp at checked

theorem table_address {scope : ground.Scope} {claim : family.FamilyClaim} {id demand : Usize}
    {entry : family.ClaimEntry} (accepted : CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Table demand) :
    demand = entry.instruction := by
  have checked := (entry_receipts (checked_source_entry accepted found)).1
  simp only [family.source_valid, node, read_vec, bind_ok] at checked
  cases held : claim.table with
  | none => simp [held] at checked
  | some snapshot =>
    simp only [held] at checked
    split at checked
    · assumption
    · simp at checked

theorem span_source {scope : ground.Scope} {claim : family.FamilyClaim} {id address : Usize}
    {entry : family.ClaimEntry} (accepted : CheckedPrefix scope claim .Accepted)
    (found : claim.entries.val[id.val]? = some entry) (node : entry.node = .Span address) :
    address = entry.instruction ∧ ∃ left right window,
      scope.input.instructions.val[address.val]? = some (.Span left right window) :=
  span_instruction node (entry_receipts (checked_source_entry accepted found)).1

theorem recurrence_key {tape : source.SourceTape} {scope : ground.Scope} {S : Sorts}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim} {id zero : Usize}
    {entry : family.ClaimEntry} {summary : recurrence.RecurrenceClaim}
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode S)
    (accepted : CheckedPrefix scope claim .Accepted) (found : claim.entries.val[id.val]? = some entry)
    (node : entry.node = .Recurrence summary zero) :
    scope.input.term_ground.val[zero.val]? = some true ∧ decode zero.val = .sym (spell summary.zero.val) :=
  recurrence_ground groundAt (recurrence_source node (entry_receipts (checked_source_entry accepted found)).1).1

private def GroundKey (scope : ground.Scope) (key : Option Usize) : Prop :=
  ∀ {id}, key = some id → scope.input.term_ground.val[id.val]? = some true

private def GroundColumns (scope : ground.Scope) (keys : family.ColumnKeys) : Prop :=
  GroundKey scope keys.left ∧ GroundKey scope keys.right

private theorem fixed_ground (scope : ground.Scope) (term : Usize) :
    GroundKey scope (fixedColumn scope.input.term_ground.deref term) := by
  intro handle held
  obtain ⟨rfl, flag⟩ := fixed_column_sound held
  exact flag

private def GroundJoin (scope : ground.Scope) : family.FamilyNode → Prop
  | .Join _ _ middle => GroundKey scope middle
  | _ => True

private theorem common_ground {scope : ground.Scope} {left right : Option Usize}
    (first : GroundKey scope left) : GroundKey scope (commonKey left right) := by
  unfold commonKey
  split
  · exact first
  · simp [GroundKey]

private theorem preferred_ground {scope : ground.Scope} {left right : Option Usize}
    (first : GroundKey scope left) (second : GroundKey scope right) : GroundKey scope (preferKey left right) := by
  cases left
  · exact second
  · exact first

private theorem stored_ground_keys {tape : source.SourceTape} {scope : ground.Scope} {S : Sorts}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode S)
    (accepted : CheckedPrefix scope claim .Accepted) {id : Usize} {entry : family.ClaimEntry}
    (found : claim.entries.val[id.val]? = some entry) :
    GroundColumns scope entry.keys ∧ GroundJoin scope entry.node := by
  generalize rank : id.val = position
  induction position using Nat.strong_induction_on generalizing id entry with
  | h position ih =>
    have prior {child : Usize} {childEntry : family.ClaimEntry} (before : child.val < id.val)
        (stored : claim.entries.deref.val[child.val]? = some childEntry) : GroundColumns scope childEntry.keys :=
      (ih child.val (rank ▸ before) (id := child) (entry := childEntry)
        (by simpa only [Runtime.Term.deref_list] using stored) rfl).1
    obtain ⟨source, metadata, _⟩ := entry_receipts (checked_source_entry accepted found)
    have earlier := source_children source
    rcases entry with ⟨instruction, node, keys, emptyFrom, empty⟩
    cases metadata with
    | empty | tabled _ => simp [GroundColumns, GroundKey, GroundJoin]
    | pair left right =>
      have flags := GroundCertificate.pair_flags (pair_seed (left := left) (right := right) rfl source)
      exact ⟨by simpa [GroundColumns, GroundKey] using flags, trivial⟩
    | span _ => exact ⟨⟨fixed_ground scope _, fixed_ground scope _⟩, trivial⟩
    | recurrence summary zero =>
      have flag := (recurrence_ground groundAt (recurrence_source (summary := summary) (zero := zero) rfl source).1).1
      exact ⟨by simpa [GroundColumns, GroundKey] using flag, trivial⟩
    | union l _ =>
      have first := prior earlier.1 l
      exact ⟨⟨common_ground first.1, common_ground first.2⟩, trivial⟩
    | meet l r =>
      obtain ⟨leftIn, rightIn⟩ := earlier
      have first := prior leftIn l
      have second := prior rightIn r
      exact ⟨⟨preferred_ground first.1 second.1, preferred_ground first.2 second.2⟩, trivial⟩
    | converse read =>
      have known := prior earlier read
      exact ⟨⟨known.2, known.1⟩, trivial⟩
    | forward read =>
      have known := prior earlier read
      exact ⟨known, trivial⟩
    | join l r fixed =>
      obtain ⟨leftIn, rightIn⟩ := earlier
      have first := prior leftIn l
      have second := prior rightIn r
      exact ⟨⟨first.1, second.2⟩, fun {middle} mt =>
        (fixed middle mt).elim (fun equal => first.2 equal) (fun equal => second.1 equal)⟩

theorem join_ground {tape : source.SourceTape} {scope : ground.Scope} {S : Sorts}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    {id left right middle : Usize} {entry : family.ClaimEntry}
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode S)
    (accepted : CheckedPrefix scope claim .Accepted) (found : claim.entries.val[id.val]? = some entry)
    (node : entry.node = .Join left right (some middle)) : scope.input.term_ground.val[middle.val]? = some true := by
  exact (node ▸ (stored_ground_keys groundAt accepted found).2) rfl

private theorem extend_entries {scope : ground.Scope} {claim : family.FamilyClaim}
    {index : Usize} {entry : family.ClaimEntry} (prior : EntriesChecked scope claim index.val)
    (read : claim.entries.val[index.val]? = some entry)
    (checked : family.entry_valid scope claim index entry = .ok true) :
    EntriesChecked scope claim (index.val + 1) := by
  intro earlier value before stored
  by_cases previous : earlier.val < index.val
  · exact prior previous stored
  · have same : earlier = index := UScalar.eq_of_val_eq (by omega)
    subst earlier
    have sameEntry := Option.some.inj (stored.symm.trans read)
    subst value
    exact checked

private theorem check_step_preserves {scope : ground.Scope} {claim : family.FamilyClaim}
    {state after : family.CheckState} (prior : CheckedPrefix scope claim state)
    (ran : family.check_step scope claim state = .ok after) : CheckedPrefix scope claim after := by
  have rejected (done : (.ok .Rejected : Result family.CheckState) = .ok after) :
      CheckedPrefix scope claim after := by
    obtain rfl := (Result.ok_injective done).symm
    trivial
  have first (notEmpty : 0 < claim.entries.val.length) (bounded : Fits scope claim)
      (checked : TableChecked scope claim)
      (done : (.ok (.Entries 0#usize) : Result family.CheckState) = .ok after) :
      CheckedPrefix scope claim after := by
    obtain rfl := (Result.ok_injective done).symm
    exact ⟨notEmpty, checked, (fun before => (Nat.not_lt_zero _ before).elim), bounded⟩
  cases state with
  | Table =>
    by_cases empty : claim.entries.val.length = 0
    · apply rejected
      simpa [family.check_step, alloc.vec.Vec.is_empty, empty] using ran
    · simp only [family.check_step, alloc.vec.Vec.is_empty, empty, decide_false, bind_ok,
        Bool.false_eq_true, ite_false] at ran
      split at ran
      · exact rejected ran
      · have bounded : Fits scope claim := by unfold Fits; scalar_tac
        cases held : claim.table with
        | none =>
          exact first (Nat.pos_of_ne_zero empty) bounded (by simp [TableChecked, held])
            (by simpa [core.option.Option.is_some, held] using ran)
        | some snapshot =>
          simp only [core.option.Option.is_some, held] at ran
          obtain ⟨initial, created, installed⟩ := returnedBind ran
          obtain rfl := (Result.ok_injective installed).symm
          exact ⟨Nat.pos_of_ne_zero empty, bounded, snapshot, held, TableCheck.initial created⟩
  | TableProgress state =>
    obtain ⟨notEmpty, bounded, snapshot, held, verified⟩ := prior
    simp only [family.check_step, held] at ran
    obtain ⟨next, step, rest⟩ := returnedBind ran
    have nextAt := TableCheck.step_preserves verified step
    cases done : next.scan with
    | Accepted =>
      rw [done] at rest
      apply first notEmpty bounded ?_ rest
      intro selected seen
      obtain rfl := Option.some.inj (held.symm.trans seen)
      exact TableCheck.accepted nextAt done
    | Rejected => rw [done] at rest; exact rejected rest
    | _ =>
      rw [done] at rest
      obtain rfl := (Result.ok_injective rest).symm
      exact ⟨notEmpty, bounded, snapshot, held, nextAt⟩
  | Entries index =>
    obtain ⟨inside, tableAt, entriesAt, bounded⟩ := prior
    simp only [family.check_step, read_vec, bind_ok] at ran
    cases read : claim.entries.val[index.val]? with
    | none => exact rejected (by simpa only [read] using ran)
    | some entry =>
      simp only [read] at ran
      obtain ⟨valid, checked, rest⟩ := returnedBind ran
      cases valid with
      | false => exact rejected (by simpa using rest)
      | true =>
        simp only [ite_true] at rest
        obtain ⟨next, moved, returned⟩ := returnedBind rest
        have advance := UScalar.add_equiv index 1#usize
        rw [moved] at advance
        have one : next.val = index.val + 1 := advance.2.1
        have extended : EntriesChecked scope claim (index.val + 1) := extend_entries entriesAt read checked
        by_cases last : next = claim.entries.len
        · have all : index.val + 1 = claim.entries.val.length := by rw [← one, last]; rfl
          by_cases root : entry.instruction = scope.input.root
          · have reached : family.CheckState.Accepted = after := Result.ok_injective
                (by simpa [last, root] using returned)
            subst after
            exact ⟨tableAt, all ▸ extended, index, entry, all, read, root, bounded⟩
          · exact rejected (by simpa [last, root] using returned)
        · have mismatch : next.val ≠ claim.entries.val.length := fun same => last (UScalar.eq_of_val_eq same)
          have reached : family.CheckState.Entries next = after := Result.ok_injective
              (by simpa [last] using returned)
          subst after
          exact ⟨by omega, tableAt, one.symm ▸ extended, bounded⟩
  | Accepted => exact (Result.ok_injective ran) ▸ prior
  | Rejected => exact (Result.ok_injective ran) ▸ prior

inductive CheckSteps (scope : ground.Scope) (claim : family.FamilyClaim) :
    family.CheckState → Nat → family.CheckState → Prop where
  | zero (state) : CheckSteps scope claim state 0 state
  | step {state next after count} : family.check_step scope claim state = .ok next →
      CheckSteps scope claim next count after → CheckSteps scope claim state (count + 1) after

/-- The checker advances at most once per reserved credit and retains the validated prefix. -/
theorem check_budget {scope : ground.Scope} {claim : family.FamilyClaim}
    {state after : family.CheckState} {work : Usize} (prior : CheckedPrefix scope claim state)
    (ran : family.check scope claim state work = .ok after) :
    CheckedPrefix scope claim after ∧ ∃ count ≤ work.val, CheckSteps scope claim state count after := by
  unfold family.check at ran
  generalize sized : work.val = remaining
  induction remaining using Nat.strong_induction_on generalizing state work with
  | h remaining ih =>
    unfold family.check_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨event, tick, rest⟩ := returnedBind ran
    unfold family.check_loop.body at tick
    dsimp only at tick
    split at tick
    · obtain ⟨budget, spent, sequence⟩ := returnedBind tick
      obtain ⟨next, ranStep, returned⟩ := returnedBind sequence
      have nextAt := check_step_preserves prior ranStep
      have decrement := UScalar.sub_equiv work 1#usize
      rw [spent, Result.match.ok] at decrement
      have consumed : work.val = budget.val + 1 := decrement.2.1
      have less : budget.val < remaining := by omega
      cases next with
      | Table | TableProgress _ | Entries _ =>
        obtain rfl := (Result.ok_injective returned).symm
        obtain ⟨valid, count, bound, trace⟩ :=
          ih budget.val less nextAt (by simpa only [family.check_loop] using rest) rfl
        exact ⟨valid, count + 1, by omega, .step ranStep trace⟩
      | Accepted | Rejected =>
        obtain rfl := (Result.ok_injective returned).symm
        obtain rfl := (Result.ok_injective rest).symm
        exact ⟨nextAt, 1, by omega, .step ranStep (.zero _)⟩
    · obtain rfl := (Result.ok_injective tick).symm
      obtain rfl := (Result.ok_injective rest).symm
      exact ⟨prior, 0, Nat.zero_le _, .zero _⟩

theorem check_preserves {scope : ground.Scope} {claim : family.FamilyClaim}
    {state after : family.CheckState} {work : Usize} (prior : CheckedPrefix scope claim state)
    (ran : family.check scope claim state work = .ok after) : CheckedPrefix scope claim after :=
  (check_budget prior ran).1

private theorem accepted_entries {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    {claim : family.FamilyClaim} (tableAt : TableChecked scope claim)
    (tested : EntriesChecked scope claim claim.entries.val.length) (limit : Nat)
    (inside : limit ≤ claim.entries.val.length) :
    (GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts →
      AgreeBefore tape raw spell decode claim.table claim.entries.deref limit) ∧
      KeyedBefore tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.deref limit ∧
      EmptyBefore tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val limit := by
  induction limit with
  | zero =>
    refine ⟨?_, fun before => (Nat.not_lt_zero _ before).elim,
      fun before => (Nat.not_lt_zero _ before).elim⟩
    intro _ earlier _ _ before
    exact (Nat.not_lt_zero earlier before).elim
  | succ index ih =>
    have here : index < claim.entries.val.length := by omega
    let cursor := Usize.ofNatCore index (here.trans claim.entries.len.hmax)
    obtain ⟨entry, read⟩ : ∃ entry, claim.entries.val[cursor.val]? = some entry :=
      ⟨_, List.getElem?_eq_getElem here⟩
    obtain ⟨prior, known, knownEmpty⟩ := ih (by omega)
    obtain ⟨source, metadata, emptiness⟩ := entry_receipts (tested (index := cursor) here read)
    have atEntry : claim.entries.deref.val[cursor.val]? = some entry := by
      simpa only [Runtime.Term.deref_list] using read
    have last {earlier : Nat} {value : family.ClaimEntry} (before : earlier < index + 1)
        (stored : claim.entries.val[earlier]? = some value) :
        earlier < index ∨ (earlier = index ∧ value = entry) := by
      by_cases previous : earlier < index
      · exact .inl previous
      · have same : earlier = index := by omega
        subst earlier
        exact .inr ⟨rfl, Option.some.inj (stored.symm.trans read)⟩
    refine ⟨?_, ?_, ?_⟩
    · intro model earlier value expression before stored typed
      rcases last before (by simpa only [Runtime.Term.deref_list] using stored) with earlierAt | ⟨rfl, rfl⟩
      · exact prior model earlierAt stored typed
      · cases value
        exact entry_exact sourceAt groundAt model bodies rfl (fun _ => tableAt)
          atEntry typed source metadata known knownEmpty (prior model)
    · intro earlier value before stored
      rcases last before (by simpa only [Runtime.Term.deref_list] using stored) with earlierAt | ⟨rfl, rfl⟩
      · exact known earlierAt stored
      · exact entry_keys atEntry groundAt metadata known
    · intro earlier value before stored bit
      rcases last before stored with earlierAt | ⟨rfl, rfl⟩
      · exact knownEmpty earlierAt stored bit
      · exact empty_accepted knownEmpty read (bit ▸ emptiness)

/-- Every endpoint key advertised by the accepted circuit constrains its relation. -/
theorem checked_keyed {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (accepted : CheckedPrefix scope claim .Accepted)
    {id : Usize} {entry : family.ClaimEntry}
    (stored : claim.entries.val[id.val]? = some entry) :
    Keyed decode entry.keys
      (pairs tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val id.val) := by
  obtain ⟨tableAt, tested, _, _, _, _, _, _⟩ := accepted
  obtain ⟨_, keysAt, _⟩ := accepted_entries sourceAt groundAt bodies tableAt tested
    claim.entries.val.length le_rfl
  have inside := (List.getElem?_eq_some_iff.mp stored).choose
  simpa only [Runtime.Term.deref_list] using keysAt inside (by simpa only [Runtime.Term.deref_list] using stored)

theorem accepted_arena {scope : ground.Scope} {claim : family.FamilyClaim}
    (accepted : CheckedPrefix scope claim .Accepted) (arena : family_spans.SpanArena) :
    CheckedPrefix scope {claim with arena := some arena} .Accepted := by
  obtain ⟨tableAt, tested, root⟩ := accepted
  refine ⟨tableAt, ?_, root⟩
  intro i entry inside read
  exact tested inside read

/-- A checked join expresses relational composition with an optional fixed separator. -/
theorem checked_join_pairs {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm}
    {claim : family.FamilyClaim} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (accepted : CheckedPrefix scope claim .Accepted)
    {id left right : Usize} {key : Option Usize} {entry : family.ClaimEntry}
    (stored : claim.entries.val[id.val]? = some entry) (node : entry.node = .Join left right key)
    (beforeLeft : left.val < id.val) (beforeRight : right.val < id.val) :
    let compiled := pairs tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val
    compiled id.val = (compiled left.val).comp (compiled right.val) := by
  have within := (List.getElem?_eq_some_iff.mp stored).choose
  obtain ⟨_, keyed, _⟩ := entry_receipts (accepted.2.1 (index := id) within stored)
  rw [node] at keyed
  generalize entry.keys = keys at keyed
  cases keyed with
  | join leftAt rightAt fixed =>
    simp only [Runtime.Term.deref_list] at leftAt rightAt
    have lhs := checked_keyed sourceAt groundAt bodies accepted leftAt
    have rhs := checked_keyed sourceAt groundAt bodies accepted rightAt
    have earlier : left.val < id.val ∧ right.val < id.val := ⟨beforeLeft, beforeRight⟩
    change pairs tape _ spell decode claim.table claim.entries.val id.val = _
    conv_lhs =>
      rw [pairs, stored]
      simp only [node, earlier, ite_true]
    cases key with
    | none => rfl
    | some key => exact keyed_join lhs rhs (fixed key rfl)

theorem checked_entry_pairs {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query expr : RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm}
    {claim : family.FamilyClaim} (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (accepted : CheckedPrefix scope claim .Accepted)
    {id : Usize} {entry : family.ClaimEntry} (stored : claim.entries.val[id.val]? = some entry)
    (typed : ExprAt tape entry.instruction expr) :
    pairs tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val id.val =
      (sourceProgram raw).pairs (sourceRel expr) := by
  obtain ⟨tableAt, tested, _⟩ := accepted
  obtain ⟨agreed, _, _⟩ := accepted_entries sourceAt groundAt bodies tableAt tested
    claim.entries.val.length le_rfl
  have exactAt := agreed automaton (List.getElem?_eq_some_iff.mp stored).choose
    (by simpa only [Runtime.Term.deref_list] using stored) typed
  simpa only [Runtime.Term.deref_list] using exactAt

/-- The accepted last node is exact for the actual root, and every cached
zero-width entry denotes an empty relation. -/
theorem check_exact {scope : ground.Scope} {tape : source.SourceTape}
    {raw : RawProgram} {query : RawExpr} {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    (sourceAt : SourceAt raw query tape)
    (groundAt : GroundCertificate.ScopeAt tape scope spell decode (sourceProgram raw).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell (sourceProgram raw).sorts)
    (bodies : tape.bodies.val = scope.input.bodies.val)
    (root : scope.input.root = tape.root)
    (accepted : CheckedPrefix scope claim .Accepted) :
    ∃ final, final + 1 = claim.entries.val.length ∧
      pairs tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val final = (sourceProgram raw).pairs (sourceRel query) ∧
      ∀ id : Usize, ∃ size, family.publication_size claim id = .ok size ∧
        (size = 1#usize ∨ (size = 0#usize ∧ pairs tape (sourceProgram raw).sorts.interp spell decode claim.table claim.entries.val id.val = ∅)) := by
  obtain ⟨tableAt, tested, cursor, entry, last, read, instruction, _⟩ := accepted
  obtain ⟨agreed, _, cached⟩ := accepted_entries sourceAt groundAt bodies tableAt tested
    claim.entries.val.length le_rfl
  have typed : ExprAt tape entry.instruction query := by
    rw [instruction, root]
    exact sourceAt.queryAt
  have exactPairs := agreed automaton (by omega : cursor.val < claim.entries.val.length)
    (by simpa only [Runtime.Term.deref_list] using read) typed
  rw [Runtime.Term.deref_list] at exactPairs
  exact ⟨cursor.val, last, exactPairs, publication_size_checked cached⟩

end RwLogVerified.FamilyCertificate
