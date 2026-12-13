import RwLogVerified.DirectTerm.Model
import RwLogVerified.SourceCertificate
import RwLogVerified.TableLookup
import RwLogVerified.ScopedSpans

/-! Sorted table lookup and coverage checks used by the finite closure checker. -/
namespace RwLogVerified.TableScan

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate
open SourceCertificate (returnedBind)

abbrev Pair := Usize × Usize

def Before (a b : Pair) : Prop :=
  a.1.val < b.1.val ∨ (a.1 = b.1 ∧ a.2.val < b.2.val)

instance (a b : Pair) : Decidable (Before a b) := by unfold Before; infer_instance

theorem before_trans {a b c : Pair} (ab : Before a b) (bc : Before b c) : Before a c := by
  unfold Before at ab bc ⊢
  rcases ab with smaller | ⟨same, second⟩ <;> rcases bc with smaller' | ⟨same', second'⟩
  · exact .inl (smaller.trans smaller')
  · exact .inl (same' ▸ smaller)
  · exact .inl (same.symm ▸ smaller')
  · exact .inr ⟨same.trans same', second.trans second'⟩

theorem before_irrefl (key : Pair) : ¬ Before key key := by simp [Before]

def ValueBefore : table.RowValue → table.RowValue → Prop
  | .Ground a, .Ground b => Before a b
  | .Ground _, .Span _ _ => True
  | .Span _ _, .Ground _ => False
  | .Span a revA, .Span b revB => a.val < b.val ∨ (a = b ∧ revA = false ∧ revB = true)

instance (a b : table.RowValue) : Decidable (ValueBefore a b) := by
  cases a <;> cases b <;> unfold ValueBefore <;> infer_instance

theorem value_before_trans {a b c : table.RowValue} (ab : ValueBefore a b) (bc : ValueBefore b c) :
    ValueBefore a c := by
  cases a <;> cases b <;> cases c <;> simp only [ValueBefore] at ab bc ⊢
  · exact before_trans ab bc
  · rcases ab with small | ⟨same, _, middle⟩ <;> rcases bc with large | ⟨same', middle', _⟩
    · exact .inl (small.trans large)
    · exact .inl (same' ▸ small)
    · exact .inl (same.symm ▸ large)
    · exact (Bool.false_ne_true (middle'.symm.trans middle)).elim

theorem value_before_irrefl (key : table.RowValue) : ¬ ValueBefore key key := by
  cases key <;> simp [ValueBefore, before_irrefl]

def Sorted (rows : List table.Row) : Prop := rows.Pairwise (fun a b => ValueBefore a.value b.value)

def HasValue (rows : List table.Row) (value : table.RowValue) : Prop := ∃ row ∈ rows, row.value = value

def Has (rows : List table.Row) (pair : Pair) : Prop := HasValue rows (.Ground pair)

def AllGround (rows : List table.Row) : Prop :=
  ∀ row ∈ rows, ∃ pair, row.value = .Ground pair

theorem ordered {rows : List table.Row} (sorted : Sorted rows) {first second : Nat} {a b : table.Row}
    (earlier : first < second) (left : rows[first]? = some a) (right : rows[second]? = some b) :
    ValueBefore a.value b.value := by
  obtain ⟨aBound, aAt⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨bBound, bAt⟩ := List.getElem?_eq_some_iff.mp right
  rw [← aAt, ← bAt]
  exact List.pairwise_iff_getElem.mp sorted first second aBound bBound earlier

theorem less_eval (a b : Pair) : table.less a b = .ok (decide (Before a b)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  unfold table.less Before
  dsimp only
  by_cases smaller : x < u
  · have atVal : x.val < u.val := by scalar_tac
    simp [atVal]
  · have notLess : ¬ x.val < u.val := by scalar_tac
    by_cases same : x = u
    · subst u
      simp
    · simp [notLess, same]

theorem equal_eval (a b : Pair) : table.equal a b = .ok (decide (a = b)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  by_cases same : x = u <;> simp [table.equal, same]

theorem value_less_eval (a b : table.RowValue) : table.value_less a b = .ok (decide (ValueBefore a b)) := by
  cases a <;> cases b <;> simp [table.value_less, ValueBefore, less_eval]
  rename_i lhs leftReverse rhs rightReverse
  by_cases smaller : lhs.val < rhs.val
  · simp [smaller]
  · by_cases same : lhs = rhs <;> cases leftReverse <;> cases rightReverse <;> simp [smaller, same]

instance : DecidableEq table.RowValue := by
  intro a b
  cases a <;> cases b
  · rename_i lhs rhs
    exact decidable_of_iff (lhs = rhs) (by simp)
  · exact isFalse (by simp)
  · exact isFalse (by simp)
  · rename_i a ar b br
    exact decidable_of_iff (a = b ∧ ar = br) (by simp)

theorem value_equal_eval (a b : table.RowValue) : table.value_equal a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [table.value_equal, equal_eval]
  rename_i lhs _ rhs _
  by_cases same : lhs = rhs <;> simp [same]

def reversedValue : table.RowValue → table.RowValue
  | .Ground (left, right) => .Ground (right, left)
  | .Span id reverse => .Span id (!reverse)

theorem reversed_eval (value : table.RowValue) : value.converse = .ok (reversedValue value) := by
  cases value with
  | Ground pair => cases pair; rfl
  | Span id reverse => cases reverse <;> rfl

theorem read_slice {α : Type} (values : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values i = .ok values.val[i.val]? := rfl

theorem read_vec {α : Type} (values : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) values.deref i = .ok values.val[i.val]? := by
  rw [read_slice, Runtime.Term.deref_list]

theorem row_read {α : Type} {values : Slice α} {i : Usize} {row : α}
    (returned : Slice.index_usize values i = .ok row) : values.val[i.val]? = some row := by
  unfold Slice.index_usize at returned
  split at returned
  · simp_all
  · simp_all

private def LeftOf (rows : List table.Row) (pair : table.RowValue) (index : Nat) : Prop :=
  ∀ {i row}, i < index → rows[i]? = some row → ValueBefore row.value pair

private def RightOf (rows : List table.Row) (pair : table.RowValue) (index : Nat) : Prop :=
  ∀ {i row}, index ≤ i → rows[i]? = some row → ¬ ValueBefore row.value pair

private theorem lower_bound_loop_spec (rows : Slice table.Row) (pair : table.RowValue) (sorted : Sorted rows.val)
    {first stop : Usize} (orderedRange : first.val ≤ stop.val) (inside : stop.val ≤ rows.val.length)
    (before : LeftOf rows.val pair first.val) (after : RightOf rows.val pair stop.val) :
    table.lower_bound_loop rows pair first stop ⦃ result =>
      result.val ≤ rows.val.length ∧ LeftOf rows.val pair result.val ∧ RightOf rows.val pair result.val ⦄ := by
  unfold table.lower_bound_loop
  apply loop.spec_decr_nat (fun (p : Usize × Usize) => p.2.val - p.1.val)
    (fun p => p.1.val ≤ p.2.val ∧ p.2.val ≤ rows.val.length ∧
      LeftOf rows.val pair p.1.val ∧ RightOf rows.val pair p.2.val)
  · rintro ⟨lo, hi⟩ ⟨order, bounded, before, after⟩
    unfold table.lower_bound_loop.body
    dsimp only at order bounded before after ⊢
    split
    · rename_i openRange
      have loLtHi : lo.val < hi.val := by scalar_tac
      step with Usize.sub_spec (x := hi) (y := lo) order as ⟨width, widthAt⟩
      step with Usize.div_spec width (y := 2#usize) (by decide) as ⟨half, halfAt⟩
      have halfVal : half.val = (hi.val - lo.val) / 2 := by simpa [widthAt] using halfAt
      have limited : lo.val + half.val < hi.val := by omega
      step with Usize.add_spec (x := lo) (y := half) (by scalar_tac) as ⟨mid, midAt⟩
      have midIn : mid.val < rows.val.length := by omega
      step with Slice.index_usize_spec rows mid midIn as ⟨row, atMid⟩
      have read : rows.val[mid.val]? = some row := by simp [atMid]
      rw [value_less_eval, bind_ok]
      by_cases goesLeft : ValueBefore row.value pair
      · simp only [goesLeft, decide_true, ite_true]
        step with Usize.add_spec (x := mid) (y := 1#usize) (by scalar_tac) as ⟨next, nextAt⟩
        refine ⟨by omega, bounded, ?_, after, by omega⟩
        intro i value earlier stored
        by_cases equal : i = mid.val
        · subst i
          rw [read] at stored
          cases Option.some.inj stored
          exact goesLeft
        · exact value_before_trans (ordered sorted (by omega) stored read) goesLeft
      · simp only [goesLeft, decide_false, Bool.false_eq_true, ite_false]
        have suffix : RightOf rows.val pair mid.val := by
          intro i value later stored smaller
          by_cases equal : i = mid.val
          · subst i
            rw [read] at stored
            cases Option.some.inj stored
            exact goesLeft smaller
          · exact goesLeft (value_before_trans (ordered sorted (by omega) read stored) smaller)
        refine (WP.spec_ok _).mpr ?_
        dsimp only
        exact ⟨by omega, by omega, before, suffix, by omega⟩
    · rename_i closed
      have equal : lo.val = hi.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨by omega, before, equal.symm ▸ after⟩
  · exact ⟨orderedRange, inside, before, after⟩

theorem lower_bound_spec (rows : Slice table.Row) (pair : table.RowValue) (sorted : Sorted rows.val) :
    table.lower_bound rows pair ⦃ result =>
      result.val ≤ rows.val.length ∧ LeftOf rows.val pair result.val ∧ RightOf rows.val pair result.val ⦄ := by
  exact lower_bound_loop_spec rows pair sorted (Nat.zero_le _) le_rfl
    (fun earlier => (Nat.not_lt_zero _ earlier).elim)
    (fun later read => by
      have inside := (List.getElem?_eq_some_iff.mp read).choose
      change rows.val.length ≤ _ at later
      omega)

theorem first_span_at {rows : Slice table.Row} {first : Usize} (sorted : Sorted rows.val)
    (returned : table.first_span rows = .ok first) :
    first.val ≤ rows.val.length ∧ ∀ i row, rows.val[i]? = some row →
      (i < first.val ↔ ∃ pair, row.value = .Ground pair) := by
  have located := lower_bound_spec rows (.Span 0#usize false) sorted
  unfold table.first_span at returned
  rw [returned, WP.spec_ok] at located
  refine ⟨located.1, ?_⟩
  intro i row read
  constructor
  · intro before
    have earlier := located.2.1 before read
    cases value : row.value with
    | Ground pair => exact ⟨pair, rfl⟩
    | Span span reverse => simp [value, ValueBefore] at earlier
  · rintro ⟨pair, isGround⟩
    by_contra later
    exact located.2.2 (Nat.le_of_not_gt later) read (by simp [isGround, ValueBefore])

theorem all_ground_of_first_span {rows : Slice table.Row} {first : Usize}
    (sorted : Sorted rows.val) (returned : table.first_span rows = .ok first)
    (finish : first.val = rows.val.length) : AllGround rows.val := by
  intro row member
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
  exact ((first_span_at sorted returned).2 i row read).mp
    (finish ▸ (List.getElem?_eq_some_iff.mp read).1)

theorem contains_value_spec (rows : Slice table.Row) (pair : table.RowValue) (sorted : Sorted rows.val) :
    table.contains_value rows pair ⦃ result => result = true ↔ HasValue rows.val pair ⦄ := by
  unfold table.contains_value
  step with lower_bound_spec rows pair sorted as ⟨index, fits, earlier, later⟩
  rw [read_slice, bind_ok]
  have sameIndex {found : Nat} {row : table.Row} (read : rows.val[found]? = some row)
      (key : row.value = pair) : found = index.val := by
    by_contra different
    rcases lt_or_gt_of_ne different with before | after
    · exact value_before_irrefl pair (key ▸ earlier before read)
    · have bound := (List.getElem?_eq_some_iff.mp read).choose
      have inside : index.val < rows.val.length := by omega
      have atIndex : rows.val[index.val]? = some rows.val[index.val] := List.getElem?_eq_getElem inside
      exact later le_rfl atIndex (key ▸ ordered sorted after atIndex read)
  cases read : rows.val[index.val]? with
  | none =>
    refine (WP.spec_ok _).mpr ⟨by simp, ?_⟩
    rintro ⟨row, inRows, key⟩
    obtain ⟨found, stored⟩ := List.mem_iff_getElem?.mp inRows
    rw [sameIndex stored key, read] at stored
    cases stored
  | some row =>
    change table.value_equal row.value pair ⦃ result => result = true ↔ HasValue rows.val pair ⦄
    rw [value_equal_eval]
    refine (WP.spec_ok _).mpr ⟨?_, ?_⟩
    · intro member
      exact ⟨row, List.mem_of_getElem? read, of_decide_eq_true member⟩
    · rintro ⟨other, inRows, key⟩
      obtain ⟨found, stored⟩ := List.mem_iff_getElem?.mp inRows
      rw [sameIndex stored key, read] at stored
      exact decide_eq_true (Option.some.inj stored ▸ key)

theorem contains_value_at {rows : Slice table.Row} {pair : table.RowValue} {answer : Bool}
    (sorted : Sorted rows.val) (returned : table.contains_value rows pair = .ok answer) :
    answer = true ↔ HasValue rows.val pair := by
  have decided := contains_value_spec rows pair sorted
  rw [returned, WP.spec_ok] at decided
  exact decided

theorem contains_spec (rows : Slice table.Row) (pair : Pair) (sorted : Sorted rows.val) :
    table.contains rows pair ⦃ result => result = true ↔ Has rows.val pair ⦄ :=
  contains_value_spec rows (.Ground pair) sorted

theorem contains_at {rows : Slice table.Row} {pair : Pair} {answer : Bool}
    (sorted : Sorted rows.val) (returned : table.contains rows pair = .ok answer) :
    answer = true ↔ Has rows.val pair := contains_value_at sorted returned

abbrev selected := TableLookup.selected
abbrev unbound := TableLookup.unbound

theorem rows_eval (snapshot : table.TableClaim) (demand : Usize) :
    table.rows snapshot demand = .ok (selected snapshot (unbound demand)) :=
  TableLookup.rows_eval snapshot demand

theorem row_at {snapshot : table.TableClaim} {demand index : Usize}
    {rows : Slice table.Row} {row : table.Row}
    (found : selected snapshot (unbound demand) = some rows) (read : rows.val[index.val]? = some row) :
    table.row_at snapshot demand index = row.value.ground := by
  simp [table.row_at, rows_eval, found, read_slice, read]

def RowProof (facts : List table.Fact) (demand : table.DemandKey) (row : table.Row) : Prop :=
  ∃ fact, facts[row.fact.val]? = some fact ∧ fact.demand = demand ∧ fact.value = row.value

def MatchesValue (demand : table.DemandKey) : table.RowValue → Prop
  | .Ground pair => table.DemandKey.accepts demand pair = .ok true
  | .Span _ _ => True

def sequenceStart (demand : table.DemandKey) (instruction : Usize) (reverse : Bool) : table.DemandKey :=
  if reverse then ⟨instruction, none, demand.right⟩ else ⟨instruction, demand.left, none⟩

def sequenceFollow (demand : table.DemandKey) (instruction : Usize) (first : Pair)
    (reverse : Bool) : table.DemandKey :=
  if reverse then ⟨instruction, demand.left, some (.Ground first.1)⟩
  else ⟨instruction, some (.Ground first.2), demand.right⟩

def sequencePair (first second : Pair) (reverse : Bool) : Pair :=
  if reverse then (second.1, first.2) else (first.1, second.2)

theorem sequence_start_eval (demand : table.DemandKey) (instruction : Usize) (reverse : Bool) :
    table.DemandKey.sequence_start demand instruction reverse = .ok (sequenceStart demand instruction reverse) := by
  cases reverse <;> rfl

theorem sequence_follow_eval (demand : table.DemandKey) (instruction : Usize) (first : Pair) (reverse : Bool) :
    table.DemandKey.sequence_follow demand instruction (.Ground first) reverse =
      .ok (sequenceFollow demand instruction first reverse) := by
  cases first
  cases reverse <;> simp [table.DemandKey.sequence_follow, sequenceFollow]

theorem sequence_pair_eval (first second : Pair) (reverse : Bool) :
    table.sequence_pair first second reverse = .ok (sequencePair first second reverse) := by
  cases reverse <;> rfl

def CheckedSeed (scope : ground.Scope) (arena : Option table.TableArena) (fact : table.Fact) : Prop :=
  fact.reason = .Leaf ∧
  ∃ stored index row, arena = some stored ∧ fact.value = .Span index false ∧
    stored.spans.val[index.val]? = some row ∧
    (∃ lhs rhs window, scope.input.instructions.val[fact.demand.instruction.val]? = some (.Span lhs rhs window)) ∧
    ∀ {tape spell expr} (M : RwLog.Interp),
      DirectReference.LeafInputAt spell tape scope.input → Function.Injective spell →
      SourceCertificate.ExprAt tape fact.demand.instruction expr →
      ScopedSpans.RowAt spell M stored.nodes stored.guards row
        (RwLog.denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr))

def valueRelation (spell : Nat → RwLog.Sym) (M : RwLog.Interp) (key : Nat → RwLog.GTerm)
    (arena : Option table.TableArena) : table.RowValue → RwLog.PRel
  | .Ground pair => {(key pair.1.val, key pair.2.val)}
  | .Span id reverse =>
    match arena with
    | some storage =>
      match storage.spans.val[id.val]? with
      | some row => ScopedSpans.rowDenotation spell M storage (ScopedSpans.orientedRow row reverse)
      | none => ∅
    | none => ∅

def ValueTyped (spell : Nat → RwLog.Sym) (arena : Option table.TableArena) : table.RowValue → Prop
  | .Ground _ => True
  | .Span id _ => ∃ stored row span, arena = some stored ∧ stored.spans.val[id.val]? = some row ∧
    DirectReference.RowSpanAt stored.nodes.deref spell stored.guards.val row span

def GroundInputs (scope : ground.Scope) (tape : source.SourceTape)
    (key : Nat → RwLog.GTerm) : Prop :=
  ∀ id : Usize, scope.input.term_ground.val[id.val]? = some true →
    ∃ raw, SourceCertificate.TermAt tape.symbols tape.terms id raw ∧
      ∀ σ, (SourceCertificate.rawPattern raw).bind σ = key id.val

def relationRows (spell : Nat → RwLog.Sym) (M : RwLog.Interp) (key : Nat → RwLog.GTerm)
    (arena : Option table.TableArena) (rows : Slice table.Row) : RwLog.PRel :=
  {point | ∃ value, HasValue rows.val value ∧ point ∈ valueRelation spell M key arena value}

/-- The checked builtin cannot relate a term to itself. -/
def DisequalityAt (scope : ground.Scope) (spell : Nat → RwLog.Sym) (M : RwLog.Interp) : Prop :=
  ∀ code : Usize, scope.input.disequality = some code → ∀ term : RwLog.GTerm,
    RwLog.Term.app (RwLog.Term.app (RwLog.Term.sym (spell code.val)) term) term ∉ M

structure SortStatesAt (scope : ground.Scope) (spell : Nat → RwLog.Sym)
    (M : RwLog.Interp) (stateAt : Usize → RwLog.GTerm → Prop) : Prop where
  total : ∀ {code column}, ground.sort_column scope.automaton code = .ok (some column) →
    ∀ term, ∃ state, state.val < scope.automaton.width.val ∧ stateAt state term
  atom : ∀ {code state}, ground.atom_state scope.automaton code = .ok (some state) →
    stateAt state (.sym (spell code.val))
  apply : ∀ {left right out a b}, stateAt left a → stateAt right b →
    ground.application_state scope.automaton left right = .ok (some out) → stateAt out (.app a b)
  reject_column : ∀ {code column state term}, ground.knows_symbol scope.automaton code = .ok true →
    ground.sort_column scope.automaton code = .ok (some column) → stateAt state term →
    ground.column_member scope.automaton column state = .ok (some false) →
    RwLog.Term.app (RwLog.Term.sym (spell code.val)) term ∉ M
  singleton : ∀ {state left right}, ground.singleton_state scope.automaton state = .ok true →
    stateAt state left → stateAt state right → left = right

def SortReductionAt (scope : ground.Scope) (spell : Nat → RwLog.Sym) (M : RwLog.Interp) : Prop :=
  ∃ stateAt, SortStatesAt scope spell M stateAt

/-- Each checked product stays within the output table, even when its scoped rows overlap. -/
def ProductCovered (scope : ground.Scope) (arena : Option table.TableArena)
    (output : Slice table.Row) (operation : machine.Binary) (first second : table.RowValue) : Prop :=
  ∀ {tape spell key} (M : RwLog.Interp),
    DirectReference.LeafInputAt spell tape scope.input → GroundInputs scope tape key →
    DisequalityAt scope spell M → SortReductionAt scope spell M →
    Function.Injective spell → Function.Injective key → ValueTyped spell arena first → ValueTyped spell arena second →
    ScopedSpans.applyRelation operation (valueRelation spell M key arena first)
      (valueRelation spell M key arena second) ⊆ relationRows spell M key arena output

theorem ground_meet_covered {scope : ground.Scope} {arena : Option table.TableArena}
    {output : Slice table.Row} {first second : Pair}
    (present : first = second → Has output.val first) :
    ProductCovered scope arena output .Meet (.Ground first) (.Ground second) := by
  intro tape spell key M _ _ _ _ _ distinct _ _ point together
  have left : point = (key first.1.val, key first.2.val) := Set.mem_singleton_iff.mp together.1
  have right : point = (key second.1.val, key second.2.val) := Set.mem_singleton_iff.mp together.2
  have equal := Prod.mk.inj (left.symm.trans right)
  have same : first = second := Prod.ext (UScalar.eq_of_val_eq (distinct equal.1))
    (UScalar.eq_of_val_eq (distinct equal.2))
  exact ⟨.Ground first, present same, Set.mem_singleton_iff.mpr left⟩

theorem ground_compose_covered {scope : ground.Scope} {arena : Option table.TableArena}
    {output : Slice table.Row} {first second : Pair}
    (present : Has output.val (first.1, second.2)) :
    ProductCovered scope arena output .Compose (.Ground first) (.Ground second) := by
  intro tape spell key M _ _ _ _ _ _ _ _ point together
  obtain ⟨middle, left, right⟩ := together
  have firstAt : (point.1, middle) = (key first.1.val, key first.2.val) := Set.mem_singleton_iff.mp left
  have secondAt : (middle, point.2) = (key second.1.val, key second.2.val) := Set.mem_singleton_iff.mp right
  have leftEndpoint := congrArg Prod.fst firstAt
  have rightEndpoint := congrArg Prod.snd secondAt
  exact ⟨.Ground (first.1, second.2), present, Set.mem_singleton_iff.mpr
    (Prod.ext leftEndpoint rightEndpoint)⟩

def sequenceTarget (demand : table.DemandKey) (instruction : Usize) (outer : table.RowValue)
    (reverse : Bool) : table.DemandKey :=
  match outer with
  | .Ground pair => sequenceFollow demand instruction pair reverse
  | .Span span flipped =>
    if reverse then ⟨instruction, demand.left, some (.Projected span flipped)⟩
    else ⟨instruction, some (.Projected span (!flipped)), demand.right⟩

theorem sequence_target_eval (demand : table.DemandKey) (instruction : Usize)
    (outer : table.RowValue) (reverse : Bool) :
    table.DemandKey.sequence_follow demand instruction outer reverse =
      .ok (sequenceTarget demand instruction outer reverse) := by
  cases outer with
  | Ground pair => exact sequence_follow_eval demand instruction pair reverse
  | Span span flipped =>
    cases reverse <;> cases flipped <;> simp [table.DemandKey.sequence_follow, sequenceTarget]

inductive PatternPath (input : machine.Input) (arena : Option table.TableArena)
    (root : table.PatternPair) : table.PatternPair → Prop where
  | root : PatternPath input arena root root
  | function {current first second} (path : PatternPath input arena root current)
      (compared : current.compare input arena = .ok (.Branch first second)) :
      PatternPath input arena root first
  | argument {current first second} (path : PatternPath input arena root current)
      (compared : current.compare input arena = .ok (.Branch first second)) :
      PatternPath input arena root second

private def active_side (right : Bool) : Option table.PatternPair → Bool
  | none => right
  | some _ => !right

def SeedRefutationAt (input : machine.Input) (snapshot : table.TableClaim)
    (demand : table.DemandKey) (clash : Usize) (pair : table.PatternPair)
    (first : Option table.PatternPair) : Prop :=
  ∃ witness root, snapshot.clashes.val[clash.val]? = some witness ∧ witness.demand = demand ∧
    table.PatternPair.new input snapshot.arena demand (active_side witness.right first) =
      .ok (some root) ∧ PatternPath input snapshot.arena root pair ∧
    ∀ {leaf}, first = some leaf → ∃ firstRoot,
      table.PatternPair.new input snapshot.arena demand witness.right = .ok (some firstRoot) ∧
      PatternPath input snapshot.arena firstRoot leaf

def SeedRefutation (input : machine.Input) (arena : Option table.TableArena)
    (demand : table.DemandKey) : Prop :=
  ∃ right root leaf, table.PatternPair.new input arena demand right = .ok (some root) ∧
    PatternPath input arena root leaf ∧ leaf.compare input arena = .ok .Clash

def StateExcluded (automaton : ground.Automaton) (first second state : Usize) : Prop :=
  ground.column_member automaton first state = .ok (some false) ∨
  ground.column_member automaton second state = .ok (some false)

def SortConflict (automaton : ground.Automaton) : table.SortProbe → Prop
  | .Ground column term => ∃ state, ground.source_state automaton term = .ok (some state) ∧
      ground.column_member automaton column state = .ok (some false)
  | .Projected first second _ limit => ∀ state : Usize, state.val < limit.val →
      StateExcluded automaton first second state

inductive SortScanned (automaton : ground.Automaton) : table.SortProbe → table.SortProbe → Prop where
  | ground (column term : Usize) :
      SortScanned automaton (.Ground column term) (.Ground column term)
  | projected {first second cursor limit : Usize}
      (excluded : ∀ state : Usize, state.val < cursor.val → StateExcluded automaton first second state) :
      SortScanned automaton (.Projected first second 0#usize limit) (.Projected first second cursor limit)

inductive SortProbeAt (scope : ground.Scope) (arena : Option table.TableArena)
    (demand : table.DemandKey) : table.SortProbe → Prop where
  | single {right root leaf sourceGuard boundGuard probe}
      (opened : table.PatternPair.new scope.input arena demand right = .ok (some root))
      (path : PatternPath scope.input arena root leaf)
      (started : table.SortProbe.new scope arena demand right leaf sourceGuard boundGuard =
        .ok (some probe)) :
      SortProbeAt scope arena demand probe
  | shared {right firstRoot first secondRoot second firstGuard secondGuard probe}
      (firstOpened : table.PatternPair.new scope.input arena demand right = .ok (some firstRoot))
      (firstPath : PatternPath scope.input arena firstRoot first)
      (secondOpened : table.PatternPair.new scope.input arena demand (!right) = .ok (some secondRoot))
      (secondPath : PatternPath scope.input arena secondRoot second)
      (started : table.SortProbe.shared scope arena demand right first second firstGuard secondGuard =
        .ok (some probe)) :
      SortProbeAt scope arena demand probe

def SeedSortRefutation (scope : ground.Scope) (arena : Option table.TableArena)
    (demand : table.DemandKey) : Prop :=
  ∃ probe, SortProbeAt scope arena demand probe ∧ SortConflict scope.automaton probe

def SortRefutationAt (scope : ground.Scope) (arena : Option table.TableArena)
    (demand : table.DemandKey) (probe : table.SortProbe) : Prop :=
  ∃ initial, SortProbeAt scope arena demand initial ∧ SortScanned scope.automaton initial probe

private theorem sort_probe_against_bound_started {scope : ground.Scope} {arena : Option table.TableArena}
    {key : table.DemandKey} {right : Bool} {port : table.PatternPort} {column : Usize}
    {guard : Option Usize} {probe : table.SortProbe}
    (ran : table.SortProbe.against_bound scope arena key right port column guard =
      .ok (some probe)) : SortScanned scope.automaton probe probe := by
  unfold table.SortProbe.against_bound at ran
  cases guard with
  | none =>
    cases port with
    | Arena _ => simp at ran
    | Source term =>
      obtain ⟨ground, _, ran⟩ := returnedBind ran
      cases ground with
      | false => simp at ran
      | true =>
        obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
        exact .ground column term
  | some offset =>
    obtain ⟨second, _, ran⟩ := returnedBind ran
    cases second with
    | none => simp at ran
    | some second =>
      obtain ⟨limit, _, ran⟩ := returnedBind ran
      cases limit with
      | none => simp at ran
      | some limit =>
        obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
        exact .projected (fun _ below => (Nat.not_lt_zero _ below).elim)

private theorem sort_probe_started {scope : ground.Scope} {arena : Option table.TableArena}
    {key : table.DemandKey} {right : Bool} {pair : table.PatternPair}
    {sourceGuard : Usize} {boundGuard : Option Usize} {probe : table.SortProbe}
    (ran : table.SortProbe.new scope arena key right pair sourceGuard boundGuard = .ok (some probe)) :
    SortScanned scope.automaton probe probe := by
  unfold table.SortProbe.new at ran
  obtain ⟨source, _, ran⟩ := returnedBind ran
  cases source with
  | none => simp at ran
  | some source =>
    obtain ⟨first, _, ran⟩ := returnedBind ran
    cases first with
    | none => simp at ran
    | some first => exact sort_probe_against_bound_started ran

private theorem shared_sort_probe_started {scope : ground.Scope} {arena : Option table.TableArena}
    {key : table.DemandKey} {right : Bool} {first second : table.PatternPair}
    {firstGuard : Usize} {secondGuard : Option Usize} {probe : table.SortProbe}
    (ran : table.SortProbe.shared scope arena key right first second firstGuard secondGuard =
      .ok (some probe)) : SortScanned scope.automaton probe probe := by
  unfold table.SortProbe.shared at ran
  split at ran
  · simp at ran
  · obtain ⟨column, _, ran⟩ := returnedBind ran
    cases column with
    | none => simp at ran
    | some column => exact sort_probe_against_bound_started ran

private theorem checked_false {bit : Option Bool}
    (ran : (match bit with
      | none => ok false
      | some accepted => if accepted then ok false else ok true) = .ok true) :
    bit = some false := by
  cases bit with
  | none => simp at ran
  | some accepted => cases accepted <;> simp_all

private theorem sort_probe_stepped {scope : ground.Scope} {initial probe : table.SortProbe}
    {result : table.SortProbeStep} (tracked : SortScanned scope.automaton initial probe)
    (ran : probe.step scope = .ok result) :
    match result with
    | .Pending next => SortScanned scope.automaton initial next
    | .Refuted => SortConflict scope.automaton initial
    | .Possible => True := by
  cases tracked with
  | ground column term =>
    simp only [table.SortProbe.step] at ran
    obtain ⟨cached, read, ran⟩ := returnedBind ran
    cases cached with
    | none =>
      obtain rfl := (Result.ok_injective ran).symm
      trivial
    | some state =>
      obtain ⟨bit, checked, ran⟩ := returnedBind ran
      cases bit with
      | none =>
        obtain rfl := (Result.ok_injective ran).symm
        trivial
      | some accepted =>
        cases accepted with
        | false =>
          obtain rfl := (Result.ok_injective ran).symm
          exact ⟨state, read, checked⟩
        | true =>
          obtain rfl := (Result.ok_injective ran).symm
          trivial
  | @projected first second cursor limit excluded =>
    simp only [table.SortProbe.step] at ran
    split at ran
    · rename_i complete
      obtain rfl := (Result.ok_injective ran).symm
      have reached : limit.val ≤ cursor.val := by scalar_tac
      exact fun state below => excluded state (by omega)
    · have advance (rejected : StateExcluded scope.automaton first second cursor)
          (advanced : (do
            let next ← cursor + 1#usize
            ok (table.SortProbeStep.Pending (.Projected first second next limit))) = .ok result) :
          match result with
          | .Pending next => SortScanned scope.automaton (.Projected first second 0#usize limit) next
          | .Refuted => SortConflict scope.automaton (.Projected first second 0#usize limit)
          | .Possible => True := by
        obtain ⟨next, moved, returned⟩ := returnedBind advanced
        obtain rfl := (Result.ok_injective returned).symm
        have add := UScalar.add_equiv cursor 1#usize
        rw [moved] at add
        have nextAt : next.val = cursor.val + 1 := add.2.1
        apply SortScanned.projected
        intro state before
        by_cases below : state.val < cursor.val
        · exact excluded state below
        · obtain rfl : state = cursor := UScalar.eq_of_val_eq (by omega)
          exact rejected
      obtain ⟨firstBit, readFirst, ran⟩ := returnedBind ran
      obtain ⟨firstBad, firstChecked, ran⟩ := returnedBind ran
      cases firstBad with
      | true =>
        rw [ite_eq_left (show true = true from rfl)] at ran
        cases result <;> exact advance (.inl (checked_false firstChecked ▸ readFirst)) ran
      | false =>
        obtain ⟨secondBit, readSecond, ran⟩ := returnedBind ran
        obtain ⟨secondBad, secondChecked, ran⟩ := returnedBind ran
        cases secondBad with
        | true =>
          rw [ite_eq_left (show true = true from rfl)] at ran
          cases result <;> exact advance (.inr (checked_false secondChecked ▸ readSecond)) ran
        | false =>
          obtain rfl := (Result.ok_injective ran).symm
          trivial

private theorem borrowed_arena (snapshot : table.TableClaim) :
    (match snapshot.arena with
      | none => ok none
      | some _ => ok snapshot.arena) = .ok snapshot.arena := by
  cases snapshot.arena <;> rfl

theorem seed_refutation_opened {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand : Usize} {entry : table.DemandRows} {after : table.Scan}
    (stored : snapshot.demands.val[demand.val]? = some entry)
    (ran : table.begin_seed_refutation scope snapshot demand = .ok after) :
    after = .Rejected ∨
      ∃ clash cursor pair, after = .RefuteSeed demand clash cursor pair none ∧
        SeedRefutationAt scope.input snapshot entry.demand clash pair none := by
  have indexed :
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice table.DemandRows)
        snapshot.demands demand = .ok entry := by
    change snapshot.demands.index_usize demand = .ok entry
    simp [alloc.vec.Vec.index_usize, stored]
  simp only [table.begin_seed_refutation, indexed, read_vec, bind_ok] at ran
  obtain ⟨found, _, ran⟩ := returnedBind ran
  cases found with
  | none => exact .inl (Result.ok_injective ran).symm
  | some clash =>
    dsimp only at ran
    cases read : snapshot.clashes.val[clash.val]? with
    | none =>
      rw [read] at ran
      exact .inl (Result.ok_injective ran).symm
    | some witness =>
      simp only [read, TableLookup.key_equal_eval, bind_ok, decide_eq_true_eq] at ran
      by_cases same : witness.demand = entry.demand
      · simp only [same, ite_true] at ran
        obtain ⟨arena, borrowed, ran⟩ := returnedBind ran
        obtain rfl := Result.ok_injective (borrowed.symm.trans (borrowed_arena snapshot))
        obtain ⟨path, _, ran⟩ := returnedBind ran
        split at ran
        · exact .inl (Result.ok_injective ran).symm
        · split at ran
          · exact .inl (Result.ok_injective ran).symm
          · obtain ⟨opened, started, ran⟩ := returnedBind ran
            cases opened with
            | none => exact .inl (Result.ok_injective ran).symm
            | some pair =>
              exact .inr ⟨clash, path.first, pair, (Result.ok_injective ran).symm,
                witness, pair, read, same, started, .root, by simp⟩
      · simp only [same, ite_false] at ran
        exact .inl (Result.ok_injective ran).symm

theorem seed_refutation_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand clash position : Usize} {entry : table.DemandRows} {pair : table.PatternPair}
    {first : Option table.PatternPair} {after : table.Scan}
    (tracked : SeedRefutationAt scope.input snapshot entry.demand clash pair first)
    (ran : table.check_seed_refutation scope snapshot demand clash position pair first = .ok after) :
    after = .Rejected ∨
      (∃ cursor next saved, after = .RefuteSeed demand clash cursor next saved ∧
        SeedRefutationAt scope.input snapshot entry.demand clash next saved) ∨
      (∃ probe, after = .RefuteSort demand probe ∧
        SortRefutationAt scope snapshot.arena entry.demand probe) ∨
      (∃ next, after = .Closure next ∧ next.val = demand.val + 1 ∧
        SeedRefutation scope.input snapshot.arena entry.demand) := by
  obtain ⟨witness, root, read, key, opened, path, saved⟩ := tracked
  simp only [table.check_seed_refutation, read_vec, bind_ok, read] at ran
  obtain ⟨arena, borrowed, ran⟩ := returnedBind ran
  obtain rfl := Result.ok_injective (borrowed.symm.trans (borrowed_arena snapshot))
  obtain ⟨window, _, ran⟩ := returnedBind ran
  split at ran
  · cases first with
    | none =>
      cases reason : witness.reason with
      | Constructor _ =>
        simp only [reason] at ran
        obtain ⟨state, compared, ran⟩ := returnedBind ran
        cases state with
        | Stop | Branch _ _ =>
          all_goals
            simp only [bind_ok, Bool.false_eq_true, ite_false] at ran
            exact .inl (Result.ok_injective ran).symm
        | Clash =>
          simp only [bind_ok, ite_true] at ran
          obtain ⟨next, advanced, accepted⟩ := returnedBind ran
          have add := UScalar.add_equiv demand 1#usize
          rw [advanced] at add
          exact .inr (.inr (.inr ⟨next, (Result.ok_injective accepted).symm, add.2.1,
            witness.right, root, pair, opened, path, compared⟩))
      | «Sort» _ sourceGuard boundGuard =>
        simp only [reason, key] at ran
        obtain ⟨probe, started, ran⟩ := returnedBind ran
        cases probe with
        | none => exact .inl (Result.ok_injective ran).symm
        | some probe =>
          exact .inr (.inr (.inl ⟨probe, (Result.ok_injective ran).symm,
            probe, .single opened path started, sort_probe_started started⟩))
      | SharedSort _ otherPath _ _ =>
        simp only [reason, key] at ran
        split at ran
        · exact .inl (Result.ok_injective ran).symm
        · split at ran
          · exact .inl (Result.ok_injective ran).symm
          · obtain ⟨openedOther, started, ran⟩ := returnedBind ran
            cases openedOther with
            | none => exact .inl (Result.ok_injective ran).symm
            | some otherRoot =>
              refine .inr (.inl ⟨otherPath.first, otherRoot, some pair,
                (Result.ok_injective ran).symm, witness, otherRoot, read, key, started, .root, ?_⟩)
              intro leaf same
              obtain rfl := Option.some.inj same
              exact ⟨root, opened, path⟩
    | some savedLeaf =>
      cases reason : witness.reason with
      | Constructor _ | «Sort» _ _ _ =>
        all_goals
          simp only [reason] at ran
          exact .inl (Result.ok_injective ran).symm
      | SharedSort _ _ firstGuard secondGuard =>
        simp only [reason, key] at ran
        obtain ⟨probe, started, ran⟩ := returnedBind ran
        cases probe with
        | none => exact .inl (Result.ok_injective ran).symm
        | some probe =>
          obtain ⟨firstRoot, firstOpened, firstPath⟩ := saved rfl
          exact .inr (.inr (.inl ⟨probe, (Result.ok_injective ran).symm, probe,
            .shared firstOpened firstPath opened path started, shared_sort_probe_started started⟩))
  · cases direction : snapshot.clash_paths.val[position.val]? with
    | none =>
      simp only [direction] at ran
      exact .inl (Result.ok_injective ran).symm
    | some side =>
      simp only [direction] at ran
      obtain ⟨state, compared, ran⟩ := returnedBind ran
      cases state with
      | Stop | Clash => exact .inl (Result.ok_injective ran).symm
      | Branch function argument =>
        have childAt : (if side then ok argument else ok function) =
            .ok (if side then argument else function) := by cases side <;> rfl
        obtain ⟨child, selected, ran⟩ := returnedBind ran
        obtain rfl := Result.ok_injective (selected.symm.trans childAt)
        obtain ⟨cursor, _, ran⟩ := returnedBind ran
        refine .inr (.inl ⟨cursor, _, first, (Result.ok_injective ran).symm,
          witness, root, read, key, opened, ?_, saved⟩)
        cases side
        · exact .function path compared
        · exact .argument path compared

theorem sort_refutation_step {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand : Usize} {entry : table.DemandRows} {probe : table.SortProbe} {after : table.Scan}
    (tracked : SortRefutationAt scope snapshot.arena entry.demand probe)
    (ran : table.check_sort_refutation scope demand probe = .ok after) :
    after = .Rejected ∨
      (∃ next, after = .RefuteSort demand next ∧ SortRefutationAt scope snapshot.arena entry.demand next) ∨
      (∃ next, after = .Closure next ∧ next.val = demand.val + 1 ∧
        SeedSortRefutation scope snapshot.arena entry.demand) := by
  obtain ⟨initial, started, scanned⟩ := tracked
  unfold table.check_sort_refutation at ran
  obtain ⟨state, stepped, returned⟩ := returnedBind ran
  have certified := sort_probe_stepped scanned stepped
  cases state with
  | Possible => exact .inl (Result.ok_injective returned).symm
  | Pending next =>
    exact .inr (.inl ⟨next, (Result.ok_injective returned).symm,
      initial, started, certified⟩)
  | Refuted =>
    obtain ⟨next, advanced, accepted⟩ := returnedBind returned
    have add := UScalar.add_equiv demand 1#usize
    rw [advanced] at add
    exact .inr (.inr ⟨next, (Result.ok_injective accepted).symm, add.2.1,
      initial, started, certified⟩)

/-- Checked guard reduction can establish that a source span has no witnesses. -/
def SeedGuardRefutation (scope : ground.Scope) (demand : table.DemandKey) : Prop :=
  ∀ {tape spell expr M}, DirectReference.LeafInputAt spell tape scope.input →
    SourceCertificate.ExprAt tape demand.instruction expr → SortReductionAt scope spell M →
    DisequalityAt scope spell M →
    RwLog.denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr) = ∅

/-- Orient the projected endpoint toward the seed in a composition. -/
def projectedValue (projection : table.SeedProjection) : table.RowValue :=
  .Span projection.span
    (if projection.demand_right then projection.endpoint_right else !projection.endpoint_right)

def projectionAt (demand : table.DemandKey) (right : Bool) : Option table.SeedProjection :=
  match if right then demand.right else demand.left with
  | some (.Projected span endpoint_right) => some { span, endpoint_right, demand_right := right }
  | _ => none

theorem projection_at_eval (demand : table.DemandKey) (right : Bool) :
    demand.seed_projection right = .ok (projectionAt demand right) := by
  cases right
  · cases left : demand.left with
    | none => simp [table.DemandKey.seed_projection, projectionAt, left]
    | some endpoint => cases endpoint <;> simp [table.DemandKey.seed_projection, projectionAt, left]
  · cases last : demand.right with
    | none => simp [table.DemandKey.seed_projection, projectionAt, last]
    | some endpoint => cases endpoint <;> simp [table.DemandKey.seed_projection, projectionAt, last]

theorem projection_operand (projection : table.SeedProjection) :
    projection.operand = .ok (projectedValue projection) := by
  rcases projection with ⟨_, endpointRight, demandRight⟩
  cases endpointRight <;> cases demandRight <;> rfl

theorem projection_endpoint {demand : table.DemandKey} {right : Bool} {projection : table.SeedProjection}
    (selected : projectionAt demand right = some projection) :
    projection.demand_right = right ∧ (if right then demand.right else demand.left) =
      some (.Projected projection.span projection.endpoint_right) := by
  unfold projectionAt at selected
  cases endpoint : (if right then demand.right else demand.left) with
  | none => simp [endpoint] at selected
  | some bound =>
    cases bound with
    | Ground _ => simp [endpoint] at selected
    | Projected _ _ =>
      simp only [endpoint] at selected
      obtain rfl := (Option.some.inj selected).symm
      exact ⟨rfl, rfl⟩

def ProjectionTyped (spell : Nat → RwLog.Sym) (arena : Option table.TableArena) :
    Option table.SeedProjection → Prop
  | none => True
  | some projection => ValueTyped spell arena (projectedValue projection)

def projectionDenotation (spell : Nat → RwLog.Sym) (M : RwLog.Interp) (key : Nat → RwLog.GTerm)
    (arena : Option table.TableArena) (projection : Option table.SeedProjection) : Option RwLog.PRel :=
  projection.map (fun selected => valueRelation spell M key arena (projectedValue selected))

def withLeft (left : Option RwLog.PRel) (source : RwLog.PRel) : RwLog.PRel :=
  match left with
  | none => source
  | some projected => ScopedSpans.applyRelation .Compose projected source

def withRight (source : RwLog.PRel) (right : Option RwLog.PRel) : RwLog.PRel :=
  match right with
  | none => source
  | some projected => ScopedSpans.applyRelation .Compose source projected

def projectedRelation (left : Option RwLog.PRel) (source : RwLog.PRel)
    (right : Option RwLog.PRel) : RwLog.PRel :=
  withRight (withLeft left source) right

/-- Empty composition excludes every source witness satisfying the projected endpoints. -/
def ProjectedSeedRefutation (scope : ground.Scope) (arena : Option table.TableArena)
    (demand : table.DemandKey) : Prop :=
  ∀ {tape spell expr M key}, DirectReference.LeafInputAt spell tape scope.input →
    SourceCertificate.ExprAt tape demand.instruction expr → GroundInputs scope tape key →
    Function.Injective spell → ProjectionTyped spell arena (projectionAt demand false) →
    ProjectionTyped spell arena (projectionAt demand true) →
    SortReductionAt scope spell M → DisequalityAt scope spell M →
    projectedRelation (projectionDenotation spell M key arena (projectionAt demand false))
      (RwLog.denoteAt M (fun _ => ∅) (SourceCertificate.sourceRel expr))
      (projectionDenotation spell M key arena (projectionAt demand true)) = ∅

def Coverage (scope : ground.Scope) (snapshot : table.TableClaim)
    (demand : table.DemandKey) (output : Slice table.Row) : source.Instruction → Prop
  | .Zero => True
  | .Span _ _ _ =>
    (∃ seed, table.restricted_seed scope snapshot.arena demand = .ok seed ∧ match seed with
      | .Unsupported => ∃ span, HasValue output.val (.Span span false)
      | .Empty => True
      | .Pair a b => Has output.val (a, b)) ∨
    SeedRefutation scope.input snapshot.arena demand ∨ SeedSortRefutation scope snapshot.arena demand ∨
    SeedGuardRefutation scope demand ∨ ProjectedSeedRefutation scope snapshot.arena demand
  | .Conv body => ∃ child, selected snapshot ⟨body, demand.right, demand.left⟩ = some child ∧
      ∀ value, HasValue child.val value → HasValue output.val (reversedValue value)
  | .Call definition => ∃ body child, scope.input.bodies.val[definition.val]? = some body ∧
      selected snapshot ⟨body, demand.left, demand.right⟩ = some child ∧
      ∀ value, HasValue child.val value → HasValue output.val value
  | .Or left right => ∃ a b, selected snapshot ⟨left, demand.left, demand.right⟩ = some a ∧
      selected snapshot ⟨right, demand.left, demand.right⟩ = some b ∧
      ∀ value, HasValue a.val value ∨ HasValue b.val value → HasValue output.val value
  | .And left right => ∃ a b, selected snapshot ⟨left, demand.left, demand.right⟩ = some a ∧
      selected snapshot ⟨right, demand.left, demand.right⟩ = some b ∧
      ∀ first second, HasValue a.val first → HasValue b.val second →
        ProductCovered scope snapshot.arena output .Meet first second
  | .Seq left right => ∃ (reverse : Bool) (a : Slice table.Row),
      selected snapshot (sequenceStart demand (if reverse then right else left) reverse) = some a ∧
      ∀ first, HasValue a.val first → ∃ b,
        selected snapshot (sequenceTarget demand (if reverse then left else right) first reverse) = some b ∧
        ∀ second, HasValue b.val second → ProductCovered scope snapshot.arena output .Compose
          (if reverse then second else first) (if reverse then first else second)

inductive BinaryRule (scope : ground.Scope) (fact first second : table.Fact) : machine.Binary → Prop where
  | meet {left right : Usize}
      (read : scope.input.instructions.val[fact.demand.instruction.val]? = some (.And left right))
      (firstAt : first.demand.instruction = left) (secondAt : second.demand.instruction = right) :
      BinaryRule scope fact first second .Meet
  | sequence {left right : Usize}
      (read : scope.input.instructions.val[fact.demand.instruction.val]? = some (.Seq left right))
      (firstAt : first.demand.instruction = left) (secondAt : second.demand.instruction = right) :
      BinaryRule scope fact first second .Compose

def CheckedFusion (scope : ground.Scope) (arena : Option table.TableArena)
    (facts : alloc.vec.Vec table.Fact) (i : Usize) (fact : table.Fact) : Prop :=
  ∃ (firstIndex secondIndex : Usize) (first second : table.Fact) (operation : machine.Binary)
    (stored : table.TableArena) (spanId : Usize) (row : machine.Row),
    firstIndex.val < i.val ∧ secondIndex.val < i.val ∧
    facts.val[firstIndex.val]? = some first ∧ facts.val[secondIndex.val]? = some second ∧
    BinaryRule scope fact first second operation ∧
    arena = some stored ∧ fact.value = .Span spanId false ∧ stored.spans.val[spanId.val]? = some row ∧
    ∀ {tape spell key} (M : RwLog.Interp),
      DirectReference.LeafInputAt spell tape scope.input → GroundInputs scope tape key →
      Function.Injective spell → ValueTyped spell arena first.value → ValueTyped spell arena second.value →
      ScopedSpans.RowAt spell M stored.nodes stored.guards row
        (ScopedSpans.applyRelation operation
          (valueRelation spell M key arena first.value) (valueRelation spell M key arena second.value))

def FactEvidence (scope : ground.Scope) (arena : Option table.TableArena)
    (facts : alloc.vec.Vec table.Fact) (i : Usize) (fact : table.Fact) : Prop :=
  table.derived scope facts.deref i fact = .ok true ∨ CheckedSeed scope arena fact ∨
    CheckedFusion scope arena facts i fact

def CheckedFacts (scope : ground.Scope) (arena : Option table.TableArena) (facts : alloc.vec.Vec table.Fact) : Prop :=
  ∀ (i : Usize) fact, facts.val[i.val]? = some fact →
    FactEvidence scope arena facts i fact

def eraseFacts (snapshot : table.TableClaim) : table.TableClaim :=
  { snapshot with
    facts := alloc.vec.Vec.new table.Fact
    products := alloc.vec.Vec.new table.Product
    clashes := alloc.vec.Vec.new table.SeedClash
    clash_paths := alloc.vec.Vec.new Bool }

@[simp] theorem selected_eraseFacts (snapshot : table.TableClaim) (demand : table.DemandKey) :
    selected (eraseFacts snapshot) demand = selected snapshot demand := by rfl

@[simp] theorem arena_eraseFacts (snapshot : table.TableClaim) :
    (eraseFacts snapshot).arena = snapshot.arena := rfl

/-- Retained rows have checked derivations. The fact vector is a proof witness
and does not have to remain in the admitted table. -/
structure DerivationsAt (scope : ground.Scope) (snapshot : table.TableClaim) : Prop where
  provenance : ∃ facts : alloc.vec.Vec table.Fact, CheckedFacts scope snapshot.arena facts ∧
    ∀ demand body, selected snapshot demand = some body →
      ∀ row ∈ body.val, RowProof facts.val demand row
  ordered : TableLookup.Sorted snapshot.demands.val
  sorted : ∀ demand body, selected snapshot demand = some body → Sorted body.val
  matching : ∀ demand body, selected snapshot demand = some body →
    ∀ row ∈ body.val, MatchesValue demand row.value

theorem DerivationsAt.rows {scope : ground.Scope} {snapshot : table.TableClaim}
    (checked : DerivationsAt scope snapshot) (demand : table.DemandKey) (body : Slice table.Row)
    (found : selected snapshot demand = some body) :
    Sorted body.val ∧ ∃ facts : alloc.vec.Vec table.Fact, CheckedFacts scope snapshot.arena facts ∧
      ∀ row ∈ body.val, RowProof facts.val demand row := by
  obtain ⟨facts, valid, checkedRows⟩ := checked.provenance
  exact ⟨checked.sorted demand body found, facts, valid, checkedRows demand body found⟩

theorem DerivationsAt.eraseFacts {scope : ground.Scope} {snapshot : table.TableClaim}
    (checked : DerivationsAt scope snapshot) : DerivationsAt scope (eraseFacts snapshot) := by
  exact ⟨by simpa only [selected_eraseFacts, arena_eraseFacts] using checked.provenance, checked.ordered,
    by simpa only [selected_eraseFacts] using checked.sorted,
    by simpa only [selected_eraseFacts] using checked.matching⟩

structure Accepted (scope : ground.Scope) (snapshot : table.TableClaim) : Prop
    extends DerivationsAt scope snapshot where
  closure : ∀ demand body instruction, selected snapshot demand = some body →
    scope.input.instructions.val[demand.instruction.val]? = some instruction → Coverage scope snapshot demand body instruction

theorem Accepted.eraseFacts {scope : ground.Scope} {snapshot : table.TableClaim}
    (checked : Accepted scope snapshot) : Accepted scope (eraseFacts snapshot) := by
  refine ⟨checked.toDerivationsAt.eraseFacts, ?_⟩
  intro demand body instruction found read
  have covered := checked.closure demand body instruction
    (by simpa only [selected_eraseFacts] using found) read
  cases instruction <;> exact covered

/-- Accepted sparse tables resolve exactly the demand keys present in the certificate. -/
theorem checked_lookup {scope : ground.Scope} {snapshot : table.TableClaim}
    {demand : table.DemandKey} {rows : Slice table.Row} (checked : Accepted scope snapshot) :
    selected snapshot demand = some rows ↔
      ∃ (index : Usize) (entry : table.DemandRows), snapshot.demands.val[index.val]? = some entry ∧
        entry.demand = demand ∧ entry.rows.deref = rows := by
  refine ⟨TableLookup.selected_entry, ?_⟩
  rintro ⟨index, entry, stored, key, body⟩
  simpa only [key, body] using TableLookup.selected_stored checked.ordered stored

structure RowsAt (snapshot : table.TableClaim) : Prop where
  ordered : TableLookup.Sorted snapshot.demands.val
  rows : ∀ (position : Nat) entry, snapshot.demands.val[position]? = some entry →
    Sorted entry.rows.val ∧ ∀ row ∈ entry.rows.val,
      RowProof snapshot.facts.val entry.demand row ∧
        MatchesValue entry.demand row.value

theorem RowsAt.lookup {snapshot : table.TableClaim} (checked : RowsAt snapshot)
    {demand : table.DemandKey} {rows : Slice table.Row} (found : selected snapshot demand = some rows) :
    Sorted rows.val ∧ ∀ row ∈ rows.val, RowProof snapshot.facts.val demand row := by
  obtain ⟨position, entry, stored, key, slice⟩ := TableLookup.selected_entry found
  have same : entry.rows.val = rows.val := by rw [← Runtime.Term.deref_list, slice]
  have evidence := checked.rows position.val entry stored
  rw [same, key] at evidence
  exact ⟨evidence.1, fun row member => (evidence.2 row member).1⟩

theorem RowsAt.matching {snapshot : table.TableClaim} (checked : RowsAt snapshot)
    {demand : table.DemandKey} {rows : Slice table.Row} (found : selected snapshot demand = some rows) :
    ∀ row ∈ rows.val, MatchesValue demand row.value := by
  obtain ⟨position, entry, stored, key, slice⟩ := TableLookup.selected_entry found
  have same : entry.rows.val = rows.val := by rw [← Runtime.Term.deref_list, slice]
  have evidence := checked.rows position.val entry stored
  rw [same, key] at evidence
  exact fun row member => (evidence.2 row member).2

end RwLogVerified.TableScan
