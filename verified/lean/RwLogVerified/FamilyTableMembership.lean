import RwLogVerified.TableCertificate
import RwLogVerified.SpanObservation

/-! Budgeted membership in checked native tables of ground and symbolic rows. -/

namespace RwLogVerified.FamilyTableMembership

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open Runtime.Term (Node)
open SourceCertificate (returnedBind)
open FamilyKeys (CacheAt IndexAt KeyResultAt PortAt ground_key_exact)
open family_membership
open alloc.vec (Vec)

/-- A decided projection agrees with a candidate's canonical source key.
On an absent projection, a flagged source key cannot denote that term. -/
theorem matches_key {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {value : GTerm}
    {resolved : Option Usize} {handle : Usize}
    (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (decoded : KeyResultAt scope.input spell key value (some resolved))
    (flagged : scope.input.term_ground.val[handle.val]? = some true) :
    resolved = some handle ↔ value = key handle.val := by
  cases resolved with
  | none =>
    constructor
    · intro impossible
      cases impossible
    · intro equal
      exact (decoded handle.val (equal.symm ▸ (scopeAt.keys _).mp flagged)).elim
  | some found =>
    have decodedValue : key found.val = value := decoded.2.2
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact decodedValue.symm
    · intro equal
      exact UScalar.eq_of_val_eq (scopeAt.key_injective (decodedValue.trans equal))

private theorem selected_exact {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {snapshot : table.TableClaim}
    {address : Usize} {rows : Slice table.Row} {lterm rterm : GTerm} {left right : Option Usize}
    (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (verified : TableScan.DerivationsAt scope snapshot)
    (selected : TableScan.selected snapshot (TableScan.unbound address) = some rows)
    (lkey : KeyResultAt scope.input spell key lterm (some left))
    (rkey : KeyResultAt scope.input spell key rterm (some right)) :
    (lterm, rterm) ∈ TableCertificate.unboundGroundPairs key snapshot address ↔
      ∃ a b, left = some a ∧ right = some b ∧ TableScan.Has rows.val (a, b) := by
  rw [TableCertificate.unboundGroundPairs, selected]
  constructor
  · rintro ⟨pair, stored, meaning⟩
    obtain ⟨lo, hi⟩ := TableCertificate.row_ground verified selected stored
    exact ⟨pair.1, pair.2,
      (matches_key scopeAt lkey lo).mpr (congrArg Prod.fst meaning).symm,
      (matches_key scopeAt rkey hi).mpr (congrArg Prod.snd meaning).symm, stored⟩
  · rintro ⟨a, b, l, r, stored⟩
    obtain ⟨lo, hi⟩ := TableCertificate.row_ground verified selected stored
    exact ⟨(a, b), stored,
      Prod.ext ((matches_key scopeAt lkey lo).mp l).symm ((matches_key scopeAt rkey hi).mp r).symm⟩

private abbrev groundPairs (key : Nat → GTerm) (claim : family.FamilyClaim) (address : Usize) : PRel :=
  match claim.table with
  | some snapshot => TableCertificate.unboundGroundPairs key snapshot address
  | none => ∅

private theorem absent_not_member {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {claim : family.FamilyClaim}
    {address : Usize} {lterm rterm : GTerm} {left right : Option Usize}
    (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (checked : ∀ snapshot, claim.table = some snapshot → TableScan.DerivationsAt scope snapshot)
    (lkey : KeyResultAt scope.input spell key lterm (some left))
    (rkey : KeyResultAt scope.input spell key rterm (some right))
    (absent : left = none ∨ right = none) :
    (lterm, rterm) ∉ groundPairs key claim address := by
  cases held : claim.table with
  | none => simp [groundPairs, held]
  | some snapshot =>
    change (lterm, rterm) ∉ (match claim.table with
      | some snapshot => TableCertificate.unboundGroundPairs key snapshot address
      | none => ∅)
    rw [held]
    cases found : TableScan.selected snapshot (TableScan.unbound address) with
    | none => simp [TableCertificate.unboundGroundPairs, found]
    | some rows =>
      have verified := checked snapshot held
      rw [selected_exact scopeAt verified found lkey rkey]
      rintro ⟨a, b, gotLeft, gotRight, _⟩
      rcases absent with absentLeft | absentRight
      · rw [absentLeft] at gotLeft
        cases gotLeft
      · rw [absentRight] at gotRight
        cases gotRight

/-- Native table membership uses the checked ground dictionary twice and
then looks up the exact pair in the certified sparse table. -/
private theorem ground_exact {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {claim : family.FamilyClaim}
    {nodes : Slice Node} {demand : Demand} {address fuel remaining : Usize}
    {cache updated : Vec Resolution} {out : Option Bool} {lterm rterm : GTerm}
    (index : IndexAt scope.input) (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (checked : ∀ snapshot, claim.table = some snapshot → TableScan.DerivationsAt scope snapshot)
    (leftAt : PortAt scope.input nodes spell key demand.left lterm)
    (rightAt : PortAt scope.input nodes spell key demand.right rterm)
    (cached : CacheAt scope.input nodes spell cache.val)
    (ran : ground_table scope.input claim nodes demand address cache fuel = .ok (out, updated, remaining)) :
    CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
      ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈
        match claim.table with | some snapshot => TableCertificate.unboundGroundPairs key snapshot address | none => ∅) := by
  change CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
    ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈ groundPairs key claim address)
  have finish {result : Option Bool} {after : Vec Resolution} {left : Usize}
      (returned : (ok (result, after, left) : Result _) = .ok (out, updated, remaining))
      (valid : CacheAt scope.input nodes spell after.val)
      (append : cache.val <+: after.val) (room : left.val ≤ fuel.val)
      (meaning : ∀ bit, result = some bit → (bit = true ↔ (lterm, rterm) ∈ groundPairs key claim address)) :
      CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
        ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈ groundPairs key claim address) := by
    have same := Result.ok_injective returned
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact ⟨valid, append, room, meaning⟩
  unfold ground_table at ran
  obtain ⟨⟨leftResult, afterLeft, fuelLeft⟩, leftRan, rest⟩ := returnedBind ran
  obtain ⟨leftCache, leftPrefix, leftFuel, leftKey⟩ := ground_key_exact index scopeAt leftAt cached leftRan
  cases leftResult with
  | none => exact finish rest leftCache leftPrefix leftFuel (by simp)
  | some left =>
    obtain ⟨⟨rightResult, afterRight, fuelRight⟩, rightRan, read⟩ := returnedBind rest
    obtain ⟨rightCache, rightPrefix, rightFuel, rightKey⟩ :=
      ground_key_exact index scopeAt rightAt leftCache rightRan
    have retains := leftPrefix.trans rightPrefix
    have room := rightFuel.trans leftFuel
    cases rightResult with
    | none => exact finish read rightCache retains room (by simp)
    | some right =>
      have absent (missing : left = none ∨ right = none)
          (returned : (ok (some false, afterRight, fuelRight) : Result _) = .ok (out, updated, remaining)) :=
        finish returned rightCache retains room (by
          intro bit equal
          obtain rfl := Option.some.inj equal
          simp [absent_not_member (claim := claim) (address := address) scopeAt checked leftKey rightKey missing])
      cases left with
      | none => exact absent (.inl rfl) read
      | some a =>
        cases right with
        | none => exact absent (.inr rfl) read
        | some b =>
          cases held : claim.table with
          | none => exact finish (result := none) (by simpa [held] using read) rightCache retains room (by simp)
          | some snapshot =>
            simp only [held, TableScan.rows_eval, bind_ok] at read
            cases selected : TableScan.selected snapshot (TableScan.unbound address) with
            | none => exact finish (result := none) (by simpa [selected] using read) rightCache retains room (by simp)
            | some rows =>
              simp only [selected] at read
              obtain ⟨native, found, returned⟩ := returnedBind read
              apply finish returned rightCache retains room
              intro bit output
              obtain rfl := Option.some.inj output
              have accepted := checked snapshot held
              rw [TableScan.contains_at (accepted.rows _ _ selected).1 found]
              simpa [groundPairs, held] using (selected_exact scopeAt accepted selected leftKey rightKey).symm

/-- A selected symbolic entry borrows a checked row in the same snapshot. -/
def SymbolicRowsAt (spell : Nat → Sym) (snapshot : table.TableClaim) (rows : Slice table.Row) : Prop :=
  ∀ id reverse, TableScan.HasValue rows.val (.Span id reverse) →
    ∃ arena row span, snapshot.arena = some arena ∧ arena.spans.val[id.val]? = some row ∧
      DirectReference.RowSpanAt arena.nodes.deref spell arena.guards.val row span

private def SymbolicSuffix (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm)
    (snapshot : table.TableClaim) (rows : Slice table.Row) (start : Nat) (point : GTerm × GTerm) : Prop :=
  ∃ i row id reverse, start ≤ i ∧ rows.val[i]? = some row ∧ row.value = .Span id reverse ∧
    point ∈ TableCertificate.valueRelation spell M key snapshot.arena (.Span id reverse)

private theorem suffix_exact {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {snapshot : table.TableClaim}
    {rows : Slice table.Row} {nodes : Slice Node} {demand : Demand} {a b : GTerm}
    {index fuel remaining : Usize} {unknown : Bool} {out : Option Bool}
    (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (rowAt : SymbolicRowsAt spell snapshot rows)
    (leftAt : PortAt scope.input nodes spell key demand.left a)
    (rightAt : PortAt scope.input nodes spell key demand.right b)
    (ran : table_member_loop (some false) index scope.input scope.automaton nodes demand fuel snapshot rows unknown =
      .ok (out, remaining)) :
    remaining.val ≤ fuel.val ∧
      (out = some true → SymbolicSuffix spell S.interp key snapshot rows index.val (a, b)) ∧
      (out = some false → unknown = false ∧ ¬ SymbolicSuffix spell S.interp key snapshot rows index.val (a, b)) := by
  generalize creditsEq : fuel.val = credits
  induction credits using Nat.strong_induction_on generalizing index fuel unknown with
  | h credits ih =>
    rw [← creditsEq]
    unfold table_member_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, checked, rest⟩ := returnedBind ran
    change table_member_loop.body (some false) scope.input scope.automaton nodes demand snapshot rows index fuel unknown = .ok tick at checked
    simp only [table_member_loop.body, TableScan.read_slice, bind_ok] at checked
    cases selected : rows.val[index.val]? with
    | none =>
      have past : rows.val.length ≤ index.val := List.getElem?_eq_none_iff.mp selected
      cases unknown with
      | false =>
        simp only [selected, Bool.false_eq_true, ite_false] at checked
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        refine ⟨Nat.le_refl _, by simp, fun _ => ⟨rfl, ?_⟩⟩
        rintro ⟨i, row, id, direction, later, read, _, _⟩
        have inside := (List.getElem?_eq_some_iff.mp read).1
        omega
      | true =>
        simp only [selected, ite_true] at checked
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨Nat.le_refl _, by simp, by simp⟩
    | some entry =>
      simp only [selected, lift, bind_ok] at checked
      cases paid : Usize.checked_sub fuel 1#usize with
      | none =>
        simp only [paid] at checked
        obtain rfl := (Result.ok_injective checked).symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
        exact ⟨Nat.le_refl _, by simp, by simp⟩
      | some balance =>
        simp only [paid] at checked
        have spend := Usize.checked_sub_bv_spec fuel 1#usize
        rw [paid] at spend
        have paidLess : balance.val < fuel.val := by scalar_tac
        cases value : entry.value with
        | Ground pair =>
          simp only [value] at checked
          obtain rfl := (Result.ok_injective checked).symm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
          exact ⟨paidLess.le, by simp, by simp⟩
        | Span id reverse =>
          obtain ⟨arena, row, span, held, stored, typed⟩ :=
            rowAt id reverse ⟨entry, List.mem_of_getElem? selected, value⟩
          simp only [value, held, Runtime.Term.deref_list, stored] at checked
          rw [ScopedSpans.oriented_eval, bind_ok] at checked
          have oriented := ScopedSpans.row_oriented typed reverse
          obtain ⟨⟨verdict, nextFuel⟩, observed, pending⟩ := returnedBind checked
          obtain ⟨room, decided⟩ :=
            SpanObservation.generated_observation scopeAt machineAt oriented leftAt rightAt observed
          have decrease := Nat.lt_of_le_of_lt room paidLess
          have meaning : TableCertificate.valueRelation spell S.interp key snapshot.arena (.Span id reverse) =
              (ScopedSpans.orientedSpan span reverse).denAt S.interp := by
            simp only [TableCertificate.valueRelation, held, stored, ScopedSpans.rowDenotation_eq oriented]
          have resume {flag : Bool} (advanced : (do
                let nextIndex ← index + 1#usize
                ok (cont (nextIndex, nextFuel, flag))) = .ok tick) :
              remaining.val ≤ fuel.val ∧
                (out = some true → SymbolicSuffix spell S.interp key snapshot rows (index.val + 1) (a, b)) ∧
                (out = some false → flag = false ∧ ¬ SymbolicSuffix spell S.interp key snapshot rows (index.val + 1) (a, b)) := by
            obtain ⟨nextIndex, increased, resumed⟩ := returnedBind advanced
            obtain rfl := (Result.ok_injective resumed).symm
            have exactIndex := UScalar.add_equiv index 1#usize
            rw [increased, Result.match.ok] at exactIndex
            have offset := exactIndex.2.1
            change nextIndex.val = index.val + 1 at offset
            obtain ⟨budget, later⟩ := ih nextFuel.val (creditsEq ▸ decrease) rest rfl
            rw [offset] at later
            exact ⟨budget.trans decrease.le, later⟩
          have earlier : SymbolicSuffix spell S.interp key snapshot rows (index.val + 1) (a, b) →
              SymbolicSuffix spell S.interp key snapshot rows index.val (a, b) := by
            rintro ⟨i, row, spanId, direction, later, read, shape, member⟩
            exact ⟨i, row, spanId, direction, by omega, read, shape, member⟩
          cases verdict with
          | none =>
            obtain ⟨budget, yes, no⟩ := resume pending
            exact ⟨budget, fun answer => earlier (yes answer), fun answer => by cases (no answer).1⟩
          | some verdict =>
            cases verdict with
            | true =>
              obtain rfl := (Result.ok_injective pending).symm
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest).symm
              exact ⟨decrease.le, fun _ => ⟨index.val, entry, id, reverse, Nat.le_refl _, selected, value,
                meaning.symm ▸ (decided true rfl).mp rfl⟩, by simp⟩
            | false =>
              obtain ⟨budget, yes, no⟩ := resume pending
              refine ⟨budget, fun answer => earlier (yes answer), fun answer => ⟨(no answer).1, ?_⟩⟩
              rintro ⟨i, other, otherId, direction, later, read, shape, member⟩
              by_cases same : i = index.val
              · subst i
                cases Option.some.inj (selected.symm.trans read)
                obtain ⟨rfl, rfl⟩ := table.RowValue.Span.inj (value.symm.trans shape)
                exact Bool.false_ne_true ((decided false rfl).mpr (meaning ▸ member))
              · exact (no answer).2 ⟨i, other, otherId, direction, by omega, read, shape, member⟩

private theorem split_rows {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {snapshot : table.TableClaim} {rows : Slice table.Row} {first : Usize} {point : GTerm × GTerm}
    (sorted : TableScan.Sorted rows.val) (located : table.first_span rows = .ok first) :
    point ∈ TableCertificate.relationRows spell M key snapshot.arena rows ↔
      point ∈ TableCertificate.decodedRows key rows ∨ SymbolicSuffix spell M key snapshot rows first.val point := by
  constructor
  · rintro ⟨value, ⟨entry, stored, shape⟩, member⟩
    cases value with
    | Ground pair => exact .inl ⟨pair, ⟨entry, stored, shape⟩, (Set.mem_singleton_iff.mp member).symm⟩
    | Span id reverse =>
      obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp stored
      have later : first.val ≤ i := by
        apply Nat.le_of_not_gt
        intro before
        obtain ⟨pair, ground⟩ := ((TableScan.first_span_at sorted located).2 i entry read).mp before
        rw [shape] at ground
        cases ground
      exact .inr ⟨i, entry, id, reverse, later, read, shape, member⟩
  · rintro (⟨pair, present, rfl⟩ | ⟨i, row, id, reverse, _, read, shape, member⟩)
    · exact ⟨.Ground pair, present, rfl⟩
    · exact ⟨.Span id reverse, ⟨row, List.mem_of_getElem? read, shape⟩, member⟩

private abbrev observedPairs (spell : Nat → Sym) (M : Interp) (key : Nat → GTerm)
    (claim : family.FamilyClaim) (address : Usize) : PRel :=
  match claim.table with
  | some snapshot => TableCertificate.unbound_pairs spell M key snapshot address
  | none => ∅

private theorem ground_subset {spell : Nat → Sym} {M : Interp} {key : Nat → GTerm}
    {claim : family.FamilyClaim} {address : Usize} :
    groundPairs key claim address ⊆ observedPairs spell M key claim address := by
  intro point member
  cases held : claim.table with
  | none => simp [groundPairs, held] at member
  | some snapshot =>
    cases read : TableScan.selected snapshot (TableScan.unbound address) with
    | none => simp [groundPairs, held, TableCertificate.unboundGroundPairs, read] at member
    | some rows =>
      have atGround : point ∈ TableCertificate.decodedRows key rows := by
        simpa [groundPairs, held, TableCertificate.unboundGroundPairs, read] using member
      obtain ⟨pair, present, rfl⟩ := atGround
      simpa only [observedPairs, held, TableCertificate.unbound_pairs, TableCertificate.pairs, read] using
        (show TableCertificate.decode key pair ∈ TableCertificate.relationRows spell M key snapshot.arena rows from
          ⟨.Ground pair, present, rfl⟩)

/-- A returned decision is exact over the selected table's ground and symbolic rows. -/
theorem table_exact {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {claim : family.FamilyClaim}
    {nodes : Slice Node} {demand : Demand} {address fuel remaining : Usize}
    {cache updated : Vec Resolution} {out : Option Bool} {lterm rterm : GTerm}
    (index : IndexAt scope.input) (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (checked : ∀ snapshot, claim.table = some snapshot → TableScan.DerivationsAt scope snapshot)
    (rowAt : ∀ snapshot rows, claim.table = some snapshot →
      TableScan.selected snapshot (TableScan.unbound address) = some rows → SymbolicRowsAt spell snapshot rows)
    (leftAt : PortAt scope.input nodes spell key demand.left lterm)
    (rightAt : PortAt scope.input nodes spell key demand.right rterm)
    (cached : CacheAt scope.input nodes spell cache.val)
    (ran : table_member scope claim nodes demand address cache fuel = .ok (out, updated, remaining)) :
    CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
      ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈
        match claim.table with
        | some snapshot => TableCertificate.unbound_pairs spell S.interp key snapshot address
        | none => ∅) := by
  unfold table_member at ran
  obtain ⟨⟨prior, nextCache, nextFuel⟩, tested, rest⟩ := returnedBind ran
  obtain ⟨valid, extendsCache, budget, groundResult⟩ :=
    ground_exact index scopeAt checked leftAt rightAt cached tested
  have finish {result : Option Bool} {left : Usize}
      (returned : (ok (result, nextCache, left) : Result _) = .ok (out, updated, remaining))
      (room : left.val ≤ nextFuel.val)
      (meaning : ∀ bit, result = some bit → (bit = true ↔ (lterm, rterm) ∈ observedPairs spell S.interp key claim address)) :
      CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
        ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈ observedPairs spell S.interp key claim address) := by
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    exact ⟨valid, extendsCache, room.trans budget, meaning⟩
  cases prior with
  | none => exact finish rest (Nat.le_refl _) (by simp)
  | some bit =>
    cases bit with
    | true =>
      apply finish rest (Nat.le_refl _)
      intro result same
      obtain rfl := Option.some.inj same
      exact ⟨fun _ => ground_subset ((groundResult true rfl).mp rfl), fun _ => rfl⟩
    | false =>
      have absent : (lterm, rterm) ∉ groundPairs key claim address :=
        fun member => Bool.false_ne_true ((groundResult false rfl).mpr member)
      cases held : claim.table with
      | none =>
        rw [← held]
        apply finish (by simpa [held] using rest) (Nat.le_refl _)
        intro result same
        obtain rfl := Option.some.inj same
        simp [observedPairs, held]
      | some snapshot =>
        rw [← held]
        simp only [held, TableScan.rows_eval, bind_ok] at rest
        cases selected : TableScan.selected snapshot (TableScan.unbound address) with
        | none =>
          apply finish (by simpa [selected] using rest) (Nat.le_refl _)
          intro result same
          obtain rfl := Option.some.inj same
          simp [observedPairs, held, TableCertificate.unbound_pairs, TableCertificate.pairs, selected]
        | some rows =>
          simp only [selected] at rest
          obtain ⟨first, located, scanning⟩ := returnedBind rest
          obtain ⟨⟨result, left⟩, scanned, returned⟩ := returnedBind scanning
          obtain ⟨room, yes, no⟩ := suffix_exact scopeAt machineAt (rowAt snapshot rows held selected) leftAt rightAt scanned
          apply finish returned room
          intro answer decided
          have membership : (lterm, rterm) ∈ observedPairs spell S.interp key claim address ↔
              SymbolicSuffix spell S.interp key snapshot rows first.val (lterm, rterm) := by
            simp only [observedPairs, held, TableCertificate.unbound_pairs, TableCertificate.pairs, selected]
            rw [split_rows ((checked snapshot held).sorted _ _ selected) located]
            have noGround : (lterm, rterm) ∉ TableCertificate.decodedRows key rows := by
              simpa only [groundPairs, held, TableCertificate.unboundGroundPairs, selected] using absent
            exact ⟨fun h => h.resolve_left noGround, .inr⟩
          cases answer with
          | true => exact ⟨fun _ => membership.mpr (yes decided), fun _ => rfl⟩
          | false => exact ⟨fun nope => (Bool.false_ne_true nope).elim,
              fun member => ((no decided).2 (membership.mp member)).elim⟩

end RwLogVerified.FamilyTableMembership
