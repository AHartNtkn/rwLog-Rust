import RwLogVerified.SynthesisIndex.Compile
import RwLogVerified.SynthesisIndex.Read

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisIndex

open RwLog.Optimized.Synthesis (Syntax Provenance)
open RwLog.Optimized.SynthesisIndex (Index)

def countResult {slots : Nat} (expected : Option (Index slots)) :
    core.result.Result U128 Error → Prop
  | .Ok count => ∃ idx, expected = some idx ∧ count.val = idx.count
  | .Err error => error = .InvalidNode ∧ expected = none

/-- Counts are the exact checked number of ordinal positions, including
several distinct derivations that may have the same observable behavior. -/
theorem count_spec {slots cap : Nat} (self : synthesis_index.Index) (root : Usize)
    (model : List (Index slots)) (h : RowsAt cap self.rows.val model) :
    synthesis_index.Index.count self root ⦃ out => countResult model[root.val]? out ⦄ := by
  have hlen := h.length_eq
  unfold synthesis_index.Index.count
  dsimp only
  split
  · rename_i hg
    have hn : model.length ≤ root.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨rfl, List.getElem?_eq_none hn⟩
  · rename_i hl
    have hb : root.val < self.rows.val.length := by scalar_tac
    obtain ⟨idx, hi, _, hcount, _⟩ := h.entry_isSome root.val hb
    step with Vec.index_usize_spec self.rows root hb as ⟨row, hrow⟩
    exact ⟨idx, hi, hrow ▸ hcount⟩

def ReadCheck {slots : Nat} (expected : Option (Index slots)) (ordinal : U128)
    (limits : synthesis_index.ReadLimits) (out : core.result.Result synthesis_index.Read Error) : Prop :=
  match expected with
  | none => out = .Err .InvalidNode
  | some idx => match out with
    | .Ok .Done => idx.count ≤ ordinal.val ∧ idx.read ordinal.val = none
    | .Ok (.Witness tokens next visited) => ordinal.val < idx.count ∧ next.val = ordinal.val + 1 ∧
      visited.val ≤ limits.visits.val ∧ tokens.val.length ≤ limits.tokens.val ∧
      ∃ program, idx.read ordinal.val = some program ∧ Encodes program tokens.val
    | .Err err => ordinal.val < idx.count ∧ ReadCapacity err

/-- Read at most one specified ordinal. The returned prefix syntax is the
selected Lean program, and a bounded failure publishes no token buffer. -/
theorem read_spec {slots cap : Nat} (self : synthesis_index.Index) (root : Usize)
    (model : List (Index slots)) (ordinal : U128) (limits : synthesis_index.ReadLimits)
    (h : RowsAt cap self.rows.val model) :
    synthesis_index.Index.read self root ordinal limits ⦃ out =>
      ReadCheck model[root.val]? ordinal limits out ⦄ := by
  unfold synthesis_index.Index.read
  step with count_spec self root model h as ⟨out, hcount⟩
  cases out with
  | Err err =>
    obtain ⟨herr, hnone⟩ := hcount
    subst err
    simp [core.result.Result.Insts.CoreOpsTry.branch, residual, WP.spec_ok, ReadCheck, hnone]
  | Ok count =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    obtain ⟨idx, hidx, hval⟩ := hcount
    rw [hidx]
    split
    · rename_i hge
      have hb : idx.count ≤ ordinal.val := by scalar_tac
      have hex := h.exact idx (List.mem_of_getElem? hidx)
      rw [WP.spec_ok]
      refine ⟨hb, ?_⟩
      cases hr : idx.read ordinal.val with
      | none => rfl
      | some p =>
        have hi := (hex ordinal.val).1 (by rw [hr]; rfl)
        omega
    · rename_i hin
      have hi : ordinal.val < idx.count := by scalar_tac
      split
      · rw [WP.spec_ok]
        exact ⟨hi, Or.inl rfl⟩
      · step with max_cells_spec as ⟨tokens, ht⟩
        split
        · rw [WP.spec_ok]
          exact ⟨hi, Or.inr (Or.inr rfl)⟩
        · rename_i htok
          have hcap : limits.tokens.val < Usize.max := by
            have hle : limits.tokens.val ≤ maxCells := by scalar_tac
            exact hle.trans_lt max_cells_lt
          have hs : RowsAt cap self.rows.deref.val model := by
            simpa only [Vec.deref, Vec.val, Slice.from_val] using h
          step with emit_spec self.rows.deref model root idx ordinal limits.depth limits.visits
            (Vec.new Token) limits.tokens hs hidx hi (by simp) hcap as ⟨reported, budget, buffer, hr⟩
          cases reported with
          | Err err =>
            simp only [bind_ok, residual, WP.spec_ok]
            exact ⟨hi, hr.2.2⟩
          | Ok _ =>
            simp only [bind_ok]
            step with U128.add_spec (x := ordinal) (y := 1#u128) (by scalar_tac) as ⟨next, hnext⟩
            step with Usize.sub_spec (x := limits.visits) (y := budget) hr.1 as ⟨visited, hver⟩
            obtain ⟨program, tokens, hprogram, htokens, hbuffer⟩ := hr.2.2
            refine ⟨hi, by scalar_tac, by omega, hr.2.1, program, hprogram, ?_⟩
            simpa [hbuffer] using htokens

end RwLogVerified.SynthesisIndex

namespace RwLogVerified.SynthesisIndex

open RwLog.Optimized.Synthesis (Atom Provenance)
open RwLog.Optimized.SynthesisIndex (index)

inductive ProvenanceAt (slots : Nat) (rows : List Row) : Nat → Provenance slots → Prop where
  | atom {id : Nat} {row : Row} {raw : NativeAtom} {a : Atom slots} :
      rows[id]? = some row → row.node = .Atom raw → atom slots raw = .ok a →
      ProvenanceAt slots rows id (.atom a)
  | sum {id : Nat} {row : Row} {left right : Usize} {a b : Provenance slots} :
      rows[id]? = some row → row.node = .Sum left right →
      ProvenanceAt slots rows left.val a → ProvenanceAt slots rows right.val b →
      ProvenanceAt slots rows id (.union a b)
  | product {id : Nat} {row : Row} {left right : Usize} {a b : Provenance slots} :
      rows[id]? = some row → row.node = .Product left right →
      ProvenanceAt slots rows left.val a → ProvenanceAt slots rows right.val b →
      ProvenanceAt slots rows id (.add a b)

theorem ProvenanceAt.index_at {slots cap : Nat} {rows : List Row}
    {model : List (RwLog.Optimized.SynthesisIndex.Index slots)} (hrows : RowsAt cap rows model)
    {id : Nat} {grammar : Provenance slots} (h : ProvenanceAt slots rows id grammar) :
    model[id]? = some (index grammar) := by
  induction h with
  | @atom id row raw a hrow hnode ha =>
    obtain ⟨idx, hi, hp, _, _⟩ := hrows.entry hrow
    have he : idx = index (.atom a) := by
      simpa [hnode, describe, ha, Except.map, index, one] using hp.symm
    rwa [he] at hi
  | @sum id row left right a b hrow hnode _ _ hl hr =>
    obtain ⟨idx, hi, hp, _, _⟩ := hrows.entry hrow
    have he : idx = index (.union a b) := by
      simpa [hnode, describe, children, hl, hr, Except.map, index, sum] using hp.symm
    rwa [he] at hi
  | @product id row left right a b hrow hnode _ _ hl hr =>
    obtain ⟨idx, hi, hp, _, _⟩ := hrows.entry hrow
    have he : idx = index (.add a b) := by
      simpa [hnode, describe, children, hl, hr, Except.map, index, product] using hp.symm
    rwa [he] at hi

/-- A represented provenance tree uses Lean's original sum/product order,
even when several syntax derivations belong to the same behavior class. -/
theorem read_provenance_spec {slots cap : Nat} (self : synthesis_index.Index) (root : Usize)
    (model : List (RwLog.Optimized.SynthesisIndex.Index slots))
    (grammar : Provenance slots) (ordinal : U128) (limits : synthesis_index.ReadLimits)
    (hrows : RowsAt cap self.rows.val model) (hgrammar : ProvenanceAt slots self.rows.val root.val grammar) :
    synthesis_index.Index.read self root ordinal limits ⦃ out =>
      ReadCheck (some (index grammar)) ordinal limits out ⦄ := by
  have hs := read_spec self root model ordinal limits hrows
  rwa [hgrammar.index_at hrows] at hs

end RwLogVerified.SynthesisIndex

namespace RwLogVerified.SynthesisIndex

open RwLog.Optimized.Synthesis (Bucket Table)
open RwLog.Optimized.SynthesisIndex (Index tableIndex)

/-- A table keeps each bucket's full provenance. Its ordinal view concatenates
those buckets in their original order. -/
inductive TableAt (slots : Nat) (rows : List Row) : Nat → Table slots → Prop where
  | empty {id : Nat} {row : Row} :
      rows[id]? = some row → row.node = .Empty → TableAt slots rows id []
  | cons {id : Nat} {row : Row} {left right : Usize} {bucket : Bucket slots} {rest : Table slots} :
      rows[id]? = some row → row.node = .Sum left right →
      ProvenanceAt slots rows left.val bucket.programs →
      TableAt slots rows right.val rest → TableAt slots rows id (bucket :: rest)

theorem TableAt.index_at {slots cap : Nat} {rows : List Row} {model : List (Index slots)}
    (hrows : RowsAt cap rows model) {id : Nat} {table : Table slots}
    (h : TableAt slots rows id table) :
    model[id]? = some (tableIndex table) := by
  induction h with
  | empty hrow hnode =>
    obtain ⟨idx, hi, hp, _, _⟩ := hrows.entry hrow
    have he : idx = tableIndex ([] : Table slots) := by
      simpa [hnode, describe, tableIndex, RwLogVerified.SynthesisIndex.empty] using hp.symm
    rwa [he] at hi
  | @cons id row left right bucket rest hrow hnode hhead _ htail =>
    obtain ⟨idx, hi, hp, _, _⟩ := hrows.entry hrow
    have he : idx = tableIndex (bucket :: rest) := by
      simpa [hnode, describe, children, hhead.index_at hrows, htail, Except.map, tableIndex, sum] using hp.symm
    rwa [he] at hi

theorem read_table_spec {slots cap : Nat} (self : synthesis_index.Index) (root : Usize)
    (model : List (Index slots)) (table : Table slots) (ordinal : U128)
    (limits : synthesis_index.ReadLimits) (hrows : RowsAt cap self.rows.val model)
    (htable : TableAt slots self.rows.val root.val table) :
    synthesis_index.Index.read self root ordinal limits ⦃ out =>
      ReadCheck (some (tableIndex table)) ordinal limits out ⦄ := by
  have hs := read_spec self root model ordinal limits hrows
  rwa [htable.index_at hrows] at hs

end RwLogVerified.SynthesisIndex
