import RwLogVerified.TableCertificate
import RwLogVerified.FamilyKeys

/-! Ground membership in checked native tables at source-term keys. -/

namespace RwLogVerified.FamilyTableMembership

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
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
    (lterm, rterm) ∈ TableCertificate.unbound_pairs key snapshot address ↔
      ∃ a b, left = some a ∧ right = some b ∧ TableScan.Has rows.val (a, b) := by
  rw [TableCertificate.unbound_pairs, TableCertificate.pairs, selected]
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

private abbrev observedPairs (key : Nat → GTerm) (claim : family.FamilyClaim) (address : Usize) : PRel :=
  match claim.table with
  | some snapshot => TableCertificate.unbound_pairs key snapshot address
  | none => ∅

private theorem absent_not_member {tape : source.SourceTape} {scope : ground.Scope}
    {spell : Nat → Sym} {key : Nat → GTerm} {S : Sorts} {claim : family.FamilyClaim}
    {address : Usize} {lterm rterm : GTerm} {left right : Option Usize}
    (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    (checked : ∀ snapshot, claim.table = some snapshot → TableScan.DerivationsAt scope snapshot)
    (lkey : KeyResultAt scope.input spell key lterm (some left))
    (rkey : KeyResultAt scope.input spell key rterm (some right))
    (absent : left = none ∨ right = none) :
    (lterm, rterm) ∉ observedPairs key claim address := by
  cases held : claim.table with
  | none => simp [observedPairs, held]
  | some snapshot =>
    change (lterm, rterm) ∉ (match claim.table with
      | some snapshot => TableCertificate.unbound_pairs key snapshot address
      | none => ∅)
    rw [held]
    cases found : TableScan.selected snapshot (TableScan.unbound address) with
    | none => simp [TableCertificate.unbound_pairs, TableCertificate.pairs, found]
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
theorem table_exact {tape : source.SourceTape} {scope : ground.Scope}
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
        match claim.table with | some snapshot => TableCertificate.unbound_pairs key snapshot address | none => ∅) := by
  change CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
    ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈ observedPairs key claim address)
  have finish {result : Option Bool} {after : Vec Resolution} {left : Usize}
      (returned : (ok (result, after, left) : Result _) = .ok (out, updated, remaining))
      (valid : CacheAt scope.input nodes spell after.val)
      (append : cache.val <+: after.val) (room : left.val ≤ fuel.val)
      (meaning : ∀ bit, result = some bit → (bit = true ↔ (lterm, rterm) ∈ observedPairs key claim address)) :
      CacheAt scope.input nodes spell updated.val ∧ cache.val <+: updated.val ∧ remaining.val ≤ fuel.val ∧
        ∀ bit, out = some bit → (bit = true ↔ (lterm, rterm) ∈ observedPairs key claim address) := by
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
              simpa [observedPairs, held] using (selected_exact scopeAt accepted selected leftKey rightKey).symm

end RwLogVerified.FamilyTableMembership
