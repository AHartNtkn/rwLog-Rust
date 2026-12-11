import RwlogCore.Funs
import RwLog.Optimized.SynthesisIndex

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisIndex

open RwLog.Optimized.Synthesis (Atom Syntax Provenance)
open RwLog.Optimized.SynthesisIndex (Index)

abbrev one {slots : Nat} (a : Atom slots) : Index slots :=
  RwLog.Optimized.SynthesisIndex.singleton (.atom a)
abbrev sum {slots : Nat} (l r : Index slots) : Index slots :=
  RwLog.Optimized.SynthesisIndex.append l r
abbrev product {slots : Nat} (l r : Index slots) : Index slots :=
  RwLog.Optimized.SynthesisIndex.product l r

abbrev Row := synthesis_index.Row
abbrev Node := synthesis_index.Node
abbrev NativeAtom := synthesis_index.Atom
abbrev Error := synthesis_index.Error

def atom (slots : Nat) : NativeAtom → Except Error (Atom slots)
  | .Zero => .ok .zero
  | .Argument => .ok .argument
  | .Environment i =>
    if h : i.val < slots then .ok (.environment ⟨i.val, h⟩) else .error .InvalidEnvironment

def children {slots : Nat} (prior : List (Index slots)) (left right : Usize) :
    Except Error (Index slots × Index slots) :=
  match prior[left.val]?, prior[right.val]? with
  | some a, some b => .ok (a, b)
  | _, _ => .error .InvalidNode

def empty (slots : Nat) : Index slots := ⟨0, fun _ => none⟩

def describe {slots : Nat} (prior : List (Index slots)) :
    Node → Except Error (Index slots)
  | .Empty => .ok (empty slots)
  | .Atom a => (atom slots a).map one
  | .Sum left right => (children prior left right).map fun (l, r) => sum l r
  | .Product left right => (children prior left right).map fun (l, r) => product l r

def bounded {slots : Nat} (limit : Nat) (result : Except Error (Index slots)) :
    Except Error (Index slots) :=
  result.bind fun idx => if idx.count ≤ limit then .ok idx else .error .CountLimit

private theorem get_append {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) (tail : List α) : (xs ++ tail)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h

theorem describe_append {slots : Nat} {prior extra : List (Index slots)} {node : Node}
    {idx : Index slots} (h : describe prior node = .ok idx) :
    describe (prior ++ extra) node = .ok idx := by
  cases node with
  | Empty | Atom => exact h
  | Sum l r | Product l r =>
    unfold describe children at h ⊢
    dsimp only at h ⊢
    cases hl : prior[l.val]? with
    | none => simp [hl, Except.map] at h
    | some a =>
      cases hr : prior[r.val]? with
      | none => simp [hl, hr, Except.map] at h
      | some b =>
        rw [get_append hl extra, get_append hr extra]
        simpa only [hl, hr] using h

/-- The arrays grow together. Every stored reference denotes an earlier row. -/
inductive RowsAt {slots : Nat} (limit : Nat) : List Row → List (Index slots) → Prop where
  | nil : RowsAt limit [] []
  | snoc {rows : List Row} {model : List (Index slots)} {row : Row} {idx : Index slots} :
    RowsAt limit rows model → describe model row.node = .ok idx →
    row.count.val = idx.count → idx.count ≤ limit → RowsAt limit (rows ++ [row]) (model ++ [idx])

theorem RowsAt.length_eq {slots limit : Nat} {rows : List Row} {model : List (Index slots)}
    (h : RowsAt limit rows model) : rows.length = model.length := by
  induction h with
  | nil => rfl
  | snoc _ _ _ _ ih => simp [ih]

theorem RowsAt.entry {slots limit : Nat} {rows : List Row} {model : List (Index slots)}
    (h : RowsAt limit rows model) {i : Nat} {row : Row} (hr : rows[i]? = some row) :
    ∃ idx, model[i]? = some idx ∧ describe model row.node = .ok idx ∧
      row.count.val = idx.count ∧ idx.count ≤ limit := by
  induction h with
  | nil => simp at hr
  | @snoc rows prior entry idx hp hd hc hl ih =>
    by_cases hi : i < rows.length
    · rw [List.getElem?_append_left hi] at hr
      obtain ⟨found, hf, hv, hcount, hlimit⟩ := ih hr
      exact ⟨found, get_append hf _, describe_append hv, hcount, hlimit⟩
    · have heq : i = rows.length := by
        have hh := (List.getElem?_eq_some_iff.1 hr).1
        simp only [List.length_append, List.length_singleton] at hh
        omega
      subst i
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hr
      have herr := Option.some.inj hr
      subst row
      refine ⟨idx, ?_, describe_append hd, hc, hl⟩
      rw [hp.length_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem RowsAt.entry_isSome {slots limit : Nat} {rows : List Row} {model : List (Index slots)}
    (h : RowsAt limit rows model) (i : Nat) (hi : i < rows.length) :
    ∃ idx, model[i]? = some idx ∧ describe model rows[i].node = .ok idx ∧
      rows[i].count.val = idx.count ∧ idx.count ≤ limit :=
  h.entry (List.getElem?_eq_getElem hi)

def countAt {slots : Nat} (expected : Except Error (Index slots)) :
    core.result.Result U128 Error → Prop
  | .Ok count => ∃ idx, expected = .ok idx ∧ count.val = idx.count
  | .Err error => expected = .error error

def childCountsAt {slots : Nat} (expected : Except Error (Index slots × Index slots)) :
    core.result.Result (U128 × U128) Error → Prop
  | .Ok (l, r) => ∃ a b, expected = .ok (a, b) ∧ l.val = a.count ∧ r.val = b.count
  | .Err error => expected = .error error

theorem child_counts_spec {slots limit : Nat} (rows : Slice Row) (model : List (Index slots))
    (left right : Usize) (h : RowsAt limit rows.val model) :
    synthesis_index.child_counts rows left right ⦃ out => childCountsAt (children model left right) out ⦄ := by
  have hlength := h.length_eq
  unfold synthesis_index.child_counts
  dsimp only
  split
  · rename_i hg
    have hn : model.length ≤ left.val := by scalar_tac
    rw [WP.spec_ok]
    simp [childCountsAt, children, List.getElem?_eq_none hn]
  · rename_i hlt
    have hl : left.val < rows.val.length := by scalar_tac
    obtain ⟨a, ha, _, hcountA, _⟩ := h.entry_isSome left.val hl
    split
    · rename_i hg
      have hn : model.length ≤ right.val := by scalar_tac
      rw [WP.spec_ok]
      simp [childCountsAt, children, ha, List.getElem?_eq_none hn]
    · rename_i hlt
      have hr : right.val < rows.val.length := by scalar_tac
      obtain ⟨b, hb, _, hcountB, _⟩ := h.entry_isSome right.val hr
      step with Slice.index_usize_spec rows left hl as ⟨l, hreadL⟩
      step with Slice.index_usize_spec rows right hr as ⟨r, hreadR⟩
      exact ⟨a, b, by simp [children, ha, hb], hreadL ▸ hcountA, hreadR ▸ hcountB⟩

theorem residual (T : Type) (err : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame Error) (.Err err) = ok (.Err err) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem node_count_spec (slots : Usize) (rows : Slice Row) (model : List (Index slots.val))
    (node : Node) (limit : U128) (h : RowsAt limit.val rows.val model) :
    synthesis_index.node_count rows node slots limit ⦃ out =>
      countAt (bounded limit.val (describe model node)) out ⦄ := by
  unfold synthesis_index.node_count
  cases node <;> dsimp only
  case Empty =>
    rw [WP.spec_ok]
    exact ⟨empty slots.val, by simp [bounded, Except.bind, describe, empty], by rfl⟩
  case Atom raw =>
    cases raw <;> dsimp only
    case Zero | Argument =>
      split
      · rename_i hz
        have hl : limit.val = 0 := by scalar_tac
        simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, atom, one, RwLog.Optimized.SynthesisIndex.singleton, hl]
      · rename_i hz
        have hl : 1 ≤ limit.val := by scalar_tac
        simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, atom, one, RwLog.Optimized.SynthesisIndex.singleton, hl]
    case Environment i =>
      split
      · rename_i hg
        have hn : ¬i.val < slots.val := by scalar_tac
        simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, atom, hn]
      · rename_i hlt
        have hi : i.val < slots.val := by scalar_tac
        split
        · rename_i hz
          have hl : limit.val = 0 := by scalar_tac
          simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, atom, one, RwLog.Optimized.SynthesisIndex.singleton, hi, hl]
        · rename_i hz
          have hl : 1 ≤ limit.val := by scalar_tac
          simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, atom, one, RwLog.Optimized.SynthesisIndex.singleton, hi, hl]
  case Sum left right =>
    step with child_counts_spec rows model left right h as ⟨out, hchild⟩
    cases out with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
      change children model left right = .error err at hchild
      simp [countAt, bounded, Except.bind, Except.map, describe, hchild]
    | Ok counts =>
      obtain ⟨l, r⟩ := counts
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨a, b, he, hl, hr⟩ := hchild
      have ha : a.count ≤ limit.val := by
        cases ea : model[left.val]? with
        | none => simp [children, ea] at he
        | some x =>
          have hlt := (List.getElem?_eq_some_iff.1 ea).1
          rw [← h.length_eq] at hlt
          obtain ⟨i, hi, _, _, hib⟩ := h.entry_isSome left.val hlt
          rw [ea] at hi
          cases hi
          unfold children at he
          rw [ea] at he
          cases er : model[right.val]? <;> simp_all
      step with U128.sub_spec (x := limit) (y := l) (by scalar_tac) as ⟨margin, hm⟩
      split
      · rename_i hg
        have hn : ¬a.count + b.count ≤ limit.val := by scalar_tac
        simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, he, sum, RwLog.Optimized.SynthesisIndex.append, hn]
      · rename_i hle
        have ht : a.count + b.count ≤ limit.val := by scalar_tac
        step with U128.add_spec (x := l) (y := r) (by scalar_tac) as ⟨total, htval⟩
        refine ⟨sum a b, ?_, ?_⟩
        · simp [bounded, Except.bind, Except.map, describe, he, sum, RwLog.Optimized.SynthesisIndex.append, ht]
        · change total.val = a.count + b.count
          scalar_tac
  case Product left right =>
    step with child_counts_spec rows model left right h as ⟨out, hchild⟩
    cases out with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
      change children model left right = .error err at hchild
      simp [countAt, bounded, Except.bind, Except.map, describe, hchild]
    | Ok counts =>
      obtain ⟨l, r⟩ := counts
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      obtain ⟨a, b, he, hl, hr⟩ := hchild
      change (if r = 0#u128 then ok (core.result.Result.Ok 0#u128) else do
        let q ← limit / r
        if l > q then ok (core.result.Result.Err synthesis_index.Error.CountLimit) else
          let n ← l * r
          ok (core.result.Result.Ok n)) ⦃ out =>
        countAt (bounded limit.val (describe model (.Product left right))) out ⦄
      split
      · rename_i hz
        have hzero : b.count = 0 := by scalar_tac
        rw [WP.spec_ok]
        refine ⟨product a b, ?_, ?_⟩
        · simp [bounded, Except.bind, Except.map, describe, he, product, RwLog.Optimized.SynthesisIndex.product, hzero]
        · simp [product, RwLog.Optimized.SynthesisIndex.product, hzero]
      · rename_i hz
        have hpos : 0 < b.count := by scalar_tac
        step with U128.div_spec (x := limit) (y := r) (by scalar_tac) as ⟨quotient, hquot⟩
        have hquot' : quotient.val = limit.val / b.count := by rwa [hr] at hquot
        split
        · rename_i hg
          have hn : ¬a.count * b.count ≤ limit.val := by
            intro hle
            have := (Nat.le_div_iff_mul_le hpos).2 hle
            scalar_tac
          simp [WP.spec_ok, countAt, bounded, Except.bind, Except.map, describe, he, product, RwLog.Optimized.SynthesisIndex.product, hn]
        · rename_i hle
          have ht : a.count * b.count ≤ limit.val := by
            apply (Nat.le_div_iff_mul_le hpos).1
            scalar_tac
          have hm : l.val * r.val ≤ U128.max := by
            rw [hl, hr]
            have hlimit := U128.le_max limit
            scalar_tac
          step with U128.mul_spec (x := l) (y := r) hm as ⟨total, htotal⟩
          refine ⟨product a b, ?_, ?_⟩
          · simp [bounded, Except.bind, Except.map, describe, he, product, RwLog.Optimized.SynthesisIndex.product, ht]
          · change total.val = a.count * b.count
            rwa [hl, hr] at htotal

end RwLogVerified.SynthesisIndex
