import RwLogVerified.SynthesisBuckets.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisBuckets

open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

theorem residual (T : Type) (err : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame Error) (.Err err) = ok (.Err err) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem span_spec (size start width : Usize) :
    synthesis_buckets.valid_span size start width ⦃ b => b = true ↔ start.val + width.val ≤ size.val ⦄ := by
  unfold synthesis_buckets.valid_span
  split
  · rw [WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    scalar_tac
  · step with Usize.sub_spec (x := size) (y := start) (by scalar_tac) as ⟨remaining, hr⟩
    scalar_tac

def Charged (before after : Usize) (out : core.result.Result Unit Error) : Prop :=
  match out with
  | .Ok _ => after.val + 1 = before.val
  | .Err error => error = .WorkLimit ∧ before.val = 0 ∧ after = before

theorem charge_spec (work : Usize) :
    synthesis_buckets.charge work ⦃ out remaining => Charged work remaining out ⦄ := by
  unfold synthesis_buckets.charge
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, by scalar_tac, rfl⟩
  · step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
    change next.val + 1 = work.val
    scalar_tac

def SearchCheck (before after : Usize) (T : Type) (spec : T → Prop)
    (out : core.result.Result T Error) : Prop :=
  after.val ≤ before.val ∧ match out with
  | .Ok value => spec value
  | .Err error => error = .WorkLimit ∧ after.val = 0

def Compared (values : List U128) (left right width : Nat) (b : Bool) : Prop :=
  b = true ↔ signature values left width = signature values right width

theorem same_spec (values : Slice U128) (left right width work : Usize)
    (hl : Span values.val left.val width.val) (hr : Span values.val right.val width.val) :
    synthesis_buckets.same values left right width work ⦃ out remaining =>
      SearchCheck work remaining Bool (Compared values.val left.val right.val width.val) out ⦄ := by
  have hspanL := hl
  have hspanR := hr
  unfold Span at hspanL hspanR
  have hspec := signature_eq_iff values.val left.val right.val width.val hl hr
  unfold synthesis_buckets.same synthesis_buckets.same_loop
  apply loop.spec_decr_nat (fun (state : Usize × Usize) => width.val - state.2.val)
    (fun state => state.1.val ≤ work.val ∧ state.2.val ≤ width.val ∧
      ∀ i < state.2.val, values.val[left.val + i]? = values.val[right.val + i]?)
  · rintro ⟨remaining, position⟩ ⟨hw, hpos, hprefix⟩
    unfold synthesis_buckets.same_loop.body
    dsimp only at hw hpos hprefix ⊢
    split
    · rename_i hlt
      have hp : position.val < width.val := by scalar_tac
      step with charge_spec remaining as ⟨charged, rest, hc⟩
      cases charged with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        obtain ⟨rfl, hz, rfl⟩ := hc
        exact ⟨hw, rfl, hz⟩
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hcharged : rest.val + 1 = remaining.val := hc
        step with Usize.add_spec (x := left) (y := position) (by scalar_tac) as ⟨li, hli⟩
        have hil : li.val < values.val.length := by scalar_tac
        step with Slice.index_usize_spec values li hil as ⟨l, hreadL⟩
        step with Usize.add_spec (x := right) (y := position) (by scalar_tac) as ⟨ri, hri⟩
        have hir : ri.val < values.val.length := by scalar_tac
        step with Slice.index_usize_spec values ri hir as ⟨r, hreadR⟩
        have hLV : values.val[left.val + position.val]? = some l := by
          rw [← hli, List.getElem?_eq_getElem hil, hreadL]
        have hRV : values.val[right.val + position.val]? = some r := by
          rw [← hri, List.getElem?_eq_getElem hir, hreadR]
        split
        · rename_i hne
          rw [WP.spec_ok]
          have hrest : rest.val ≤ work.val := by omega
          refine ⟨hrest, ?_⟩
          change false = true ↔ _
          simp only [Bool.false_eq_true, false_iff]
          intro he
          have hm := hspec.mp he position.val hp
          rw [hLV, hRV] at hm
          exact (bne_iff_ne.mp hne) (Option.some.inj hm)
        · rename_i hn
          have he : l = r := not_ne_iff.mp (fun he => hn (bne_iff_ne.mpr he))
          step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, heq⟩
          have hnext : next.val = position.val + 1 := by scalar_tac
          refine ⟨by omega, by omega, ?_, by omega⟩
          intro i hi
          by_cases heq : i = position.val
          · rw [heq, hLV, hRV, he]
          · exact hprefix i (by omega)
    · rename_i hge
      have he : position.val = width.val := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hw, ?_⟩
      change true = true ↔ _
      exact ⟨fun _ => hspec.mpr (by simpa [he] using hprefix), fun _ => rfl⟩
  · exact ⟨le_rfl, by simp, by simp⟩

def Before (buckets : List RawBucket) (values : List U128) (width wanted stop : Nat) : Prop :=
  ∀ i < stop, ∀ row, buckets[i]? = some row →
    signature values row.start.val width ≠ signature values wanted width

def Found (buckets : List RawBucket) (values : List U128) (width wanted : Nat) (position : Usize) : Prop :=
  position.val ≤ buckets.length ∧ Before buckets values width wanted position.val ∧
    (position.val < buckets.length →
      ∃ row, buckets[position.val]? = some row ∧
        signature values row.start.val width = signature values wanted width)

theorem find_spec (buckets : Slice RawBucket) (values : Slice U128) (wanted width work : Usize)
    (hkeys : ∀ row ∈ buckets.val, Span values.val row.start.val width.val)
    (hwanted : Span values.val wanted.val width.val) :
    synthesis_buckets.find buckets values wanted width work ⦃ out remaining =>
      SearchCheck work remaining Usize (Found buckets.val values.val width.val wanted.val) out ⦄ := by
  unfold synthesis_buckets.find synthesis_buckets.find_loop
  apply loop.spec_decr_nat (fun (state : Usize × Usize) => buckets.val.length - state.2.val)
    (fun state => state.1.val ≤ work.val ∧ state.2.val ≤ buckets.val.length ∧
      Before buckets.val values.val width.val wanted.val state.2.val)
  · rintro ⟨remaining, position⟩ ⟨hw, hpos, hbefore⟩
    unfold synthesis_buckets.find_loop.body
    dsimp only at hw hpos hbefore ⊢
    split
    · rename_i hlt
      have hp : position.val < buckets.val.length := by scalar_tac
      step with charge_spec remaining as ⟨charged, budget, hc⟩
      cases charged with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        obtain ⟨rfl, hz, rfl⟩ := hc
        exact ⟨hw, rfl, hz⟩
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hcharged : budget.val + 1 = remaining.val := hc
        step with Slice.index_usize_spec buckets position hp as ⟨row, hread⟩
        have hrow : buckets.val[position.val]? = some row := by rw [List.getElem?_eq_getElem hp, hread]
        step with same_spec values row.start wanted width budget
          (hkeys row (List.mem_of_getElem? hrow)) hwanted as ⟨out, rest, hsearch⟩
        obtain ⟨hsame, heq⟩ := hsearch
        have hrest : rest.val ≤ work.val := by omega
        cases out with
        | Err error =>
          simp only [bind_ok, residual, WP.spec_ok]
          exact ⟨hrest, heq⟩
        | Ok b =>
          simp only [bind_ok]
          split
          · rename_i hb
            rw [WP.spec_ok]
            exact ⟨hrest, hpos, hbefore, fun _ => ⟨row, hrow, heq.mp hb⟩⟩
          · rename_i hb
            have hne : signature values.val row.start.val width.val ≠ signature values.val wanted.val width.val :=
              fun he => hb (heq.mpr he)
            step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hinc⟩
            have hval : next.val = position.val + 1 := by scalar_tac
            refine ⟨hrest, by omega, ?_, by omega⟩
            intro i hi found hfound
            by_cases he : i = position.val
            · subst i
              rw [hrow] at hfound
              cases hfound
              exact hne
            · exact hbefore i (by omega) found hfound
    · rename_i hge
      have he : position.val = buckets.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hw, hpos, hbefore, fun h => False.elim (by omega)⟩
  · exact ⟨le_rfl, by simp, by simp [Before]⟩

def Checked (base : Slice Node) (limits : synthesis_buckets.Limits) : core.result.Result Unit Error → Prop
  | .Ok _ => base.val.length ≤ limits.nodes.val ∧ limits.nodes.val ≤ maxCells ∧ limits.buckets.val ≤ maxCells
  | .Err error => error = .NodeLimit ∨ error = .BucketLimit

theorem check_spec (base : Slice Node) (limits : synthesis_buckets.Limits) :
    synthesis_buckets.check base limits ⦃ out => Checked base limits out ⦄ := by
  unfold synthesis_buckets.check
  have hcap : synthesis_buckets.MAX_CELLS ⦃ n => n.val = maxCells ⦄ := by
    simpa only [synthesis_buckets.MAX_CELLS, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec
  step with hcap as ⟨cap, hval⟩
  split
  · rw [WP.spec_ok]
    exact Or.inl rfl
  · rename_i hn
    split
    · rw [WP.spec_ok]
      exact Or.inl rfl
    · rename_i hb
      split
      · rw [WP.spec_ok]
        exact Or.inr rfl
      · rename_i hrow
        rw [WP.spec_ok]
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

def BucketValid (base : Slice Node) (values : Slice U128) (width : Usize) (row : RawBucket) : Prop :=
  row.root.val < base.val.length ∧ Span values.val row.start.val width.val

def BucketCheck (base : Slice Node) (values : Slice U128) (width : Usize) (row : RawBucket) :
    core.result.Result Unit Error → Prop
  | .Ok _ => BucketValid base values width row
  | .Err e => e = .InvalidBucket ∧ ¬BucketValid base values width row

theorem check_bucket_spec (base : Slice Node) (values : Slice U128) (width : Usize) (row : RawBucket) :
    synthesis_buckets.check_bucket row base values width ⦃ out => BucketCheck base values width row out ⦄ := by
  unfold synthesis_buckets.check_bucket
  dsimp only
  split
  · rename_i hbr
    rw [WP.spec_ok]
    refine ⟨rfl, fun h => ?_⟩
    have := h.1
    scalar_tac
  · rename_i hroot
    have hr : row.root.val < base.val.length := by scalar_tac
    step with span_spec values.len row.start width as ⟨good, hgood⟩
    have he : good = true ↔ Span values.val row.start.val width.val := hgood
    split
    · rename_i htrue
      rw [WP.spec_ok]
      exact ⟨hr, he.mp htrue⟩
    · rename_i hfalse
      rw [WP.spec_ok]
      exact ⟨rfl, fun h => hfalse (he.mpr h.2)⟩

end RwLogVerified.SynthesisBuckets
