import RwlogRelational.Funs

/-! Exact agenda and source-column effects of the extracted restriction seed. -/

namespace RwLogVerified.RelationalSeed

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational
open alloc.vec (Vec)

/-- Preserve an existing pin, or record a new pin and exactly one agenda entry. -/
inductive PinEffect (before : restriction.Domains) (port bound : Usize) : restriction.Domains → Prop where
  | existing {previous : Usize} (stored : before.roots.val[port.val]? = some (some previous)) :
      PinEffect before port bound before
  | inserted {after : restriction.Domains} (vacant : before.roots.val[port.val]? = some none)
      (roots : after.roots.val = before.roots.val.set port.val (some bound))
      (agenda : after.agenda.val = before.agenda.val ++ [(port, bound)])
      (frame : after = { before with roots := after.roots, agenda := after.agenda }) :
      PinEffect before port bound after

private theorem returned {α : Type} {run : Result α} {post : α → Prop} (checked : WP.spec run post) :
    ∃ value, run = .ok value ∧ post value := by
  induction run using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

private theorem read_vec {α : Type} {cells : Vec α} {position : Usize} {cell : α}
    (read : cells.val[position.val]? = some cell) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice α) cells position = .ok cell := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, read]

private theorem read_mut {α : Type} {cells : Vec α} {position : Usize} {cell : α}
    (read : cells.val[position.val]? = some cell) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) cells position = .ok (cell, Vec.set cells position) := by
  simp only [Vec.index_mut_slice_index, Vec.index_mut_usize, ← Vec.index_slice_index, read_vec read,
    bind_tc_eq, bind_ok]

theorem pin_spec (before : restriction.Domains) (port bound : Usize)
    (inside : port.val < before.roots.val.length)
    (room : before.roots.val[port.val]? = some none → before.agenda.val.length < Usize.max) :
    restriction.Domains.pin before port bound ⦃ after => PinEffect before port bound after ⦄ := by
  have read := List.getElem?_eq_getElem inside
  cases previous : before.roots.val[port.val] with
  | some value =>
    have stored := read.trans (congrArg some previous)
    have loaded := read_vec stored
    rw [Vec.index_slice_index] at loaded
    simpa [restriction.Domains.pin, loaded, core.option.Option.is_none, WP.spec_ok] using
      (PinEffect.existing (port := port) (bound := bound) stored)
  | none =>
    have vacant := read.trans (congrArg some previous)
    have loaded := read_vec vacant
    have writable := read_mut vacant
    rw [Vec.index_slice_index] at loaded
    rw [Vec.index_mut_slice_index] at writable
    obtain ⟨agenda, pushed, queue⟩ := returned (Vec.push_spec before.agenda (port, bound) (room vacant))
    have updated : PinEffect before port bound
        { before with roots := before.roots.set port (some bound), agenda := agenda } :=
      .inserted vacant (Vec.set_val_eq ..) queue rfl
    simpa [restriction.Domains.pin, loaded, writable, core.option.Option.is_none, pushed, WP.spec_ok] using updated

/-- A seed value is a handle from the selected column of a finite alternative. -/
def FiniteColumn (tables : Slice demand.Table) (item : product.Alternative) (index bound : Usize) : Prop :=
  match item with
  | .Source left right _ _ => (index.val = 0 ∧ bound = left) ∨ (index.val = 1 ∧ bound = right)
  | .Finite table row => ∃ selected stored, tables.val[table.val]? = some selected ∧
      selected.family.delta.val[row.val]? = some stored ∧ stored.val[index.val]? = some bound
  | .Scoped _ _ => False

/-- Eligible tokens are singleton nonsymbolic factors with an indexed port argument. -/
inductive SeedEffect (before : restriction.Domains) (port : Usize) (factor : product.Union)
    (arguments : Slice Usize) (tables : Slice demand.Table) : restriction.Domains → Prop where
  | ignored (ineligible : factor.symbolic = true ∨ factor.items.val.length ≠ 1 ∨ port ∉ arguments.val) :
      SeedEffect before port factor arguments tables before
  | pinned {after : restriction.Domains} {item : product.Alternative} {index bound : Usize}
      (finite : factor.symbolic = false) (single : factor.items.val = [item])
      (selected : arguments.val[index.val]? = some port)
      (first : ∀ earlier : Nat, earlier < index.val → arguments.val[earlier]? ≠ some port)
      (column : FiniteColumn tables item index bound) (effect : PinEffect before port bound after) :
      SeedEffect before port factor arguments tables after

private theorem FiniteColumn.read {tables : Slice demand.Table} {item : product.Alternative}
    {index bound : Usize} (stored : FiniteColumn tables item index bound) :
    restriction.Alternative.column item tables index = .ok bound := by
  cases item with
  | Source x y _ _ =>
    rcases stored with ⟨atLeft, rfl⟩ | ⟨atRight, rfl⟩
    · have zero : index = 0#usize := UScalar.eq_of_val_eq atLeft
      simp [restriction.Alternative.column, zero]
    · have one : index = 1#usize := UScalar.eq_of_val_eq atRight
      simp [restriction.Alternative.column, one]
  | Finite table row =>
    obtain ⟨selected, tuple, tableAt, rowAt, cellAt⟩ := stored
    have get : tables.index_usize table = .ok selected := by simp [Slice.index_usize, tableAt]
    rw [restriction.Alternative.column, get, bind_ok, read_vec rowAt, bind_ok]
    exact read_vec cellAt
  | Scoped => cases stored

/-- A successful lookup pins precisely the value at the first matching
argument. Absent ports and ineligible factors leave the state untouched. -/
theorem seed_spec (before : restriction.Domains) (port : Usize) (factor : product.Union)
    (arguments : Slice Usize) (tables : Slice demand.Table)
    (inside : port.val < before.roots.val.length)
    (room : before.roots.val[port.val]? = some none → before.agenda.val.length < Usize.max)
    (typed : ∀ item, factor.symbolic = false → factor.items.val = [item] →
      ∀ index : Usize, arguments.val[index.val]? = some port → ∃ bound, FiniteColumn tables item index bound) :
    before.seed port factor arguments tables ⦃ after => SeedEffect before port factor arguments tables after ⦄ := by
  unfold restriction.Domains.seed
  split
  · rename_i symbolic
    exact (WP.spec_ok _).mpr (.ignored (.inl symbolic))
  · have finite : factor.symbolic = false := by simp_all
    simp (config := { zetaHave := true }) only [bne_iff_ne]
    split
    · rename_i notOne
      have many : factor.items.val.length ≠ 1 := by scalar_tac
      exact (WP.spec_ok _).mpr (.ignored (.inr (.inl many)))
    · have one : factor.items.val.length = 1 := by scalar_tac
      obtain ⟨item, single⟩ := List.length_eq_one_iff.mp one
      have loaded : factor.items.val[(0#usize).val]? = some item := by simp [single]
      unfold restriction.Domains.seed_loop
      apply loop.spec_decr_nat (fun index : Usize => arguments.val.length - index.val)
        (fun index => index.val ≤ arguments.val.length ∧ ∀ j < index.val, arguments.val[j]? ≠ some port)
      · intro index ⟨bounded, first⟩
        simp only [restriction.Domains.seed_loop.body]
        split
        · have active : index.val < arguments.val.length := by scalar_tac
          let arg := arguments.val[index.val]
          have selected : arguments.val[index.val]? = some arg := List.getElem?_eq_getElem active
          have read : arguments.index_usize index = .ok arg := by simp [Slice.index_usize, selected]
          rw [read, bind_ok]
          split
          · rename_i found
            rw [found] at selected
            obtain ⟨bound, column⟩ := typed _ finite single index selected
            obtain ⟨after, called, effect⟩ := returned (pin_spec before port bound inside room)
            rw [read_vec loaded, bind_ok, column.read, bind_ok, called, bind_ok, WP.spec_ok]
            exact SeedEffect.pinned finite single selected first column effect
          · rename_i skipped
            obtain ⟨next, call, advanced⟩ := returned (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
            rw [call, bind_ok, WP.spec_ok]
            have moved : next.val = index.val + 1 := advanced
            refine ⟨⟨by omega, ?_⟩, by omega⟩
            intro j inPrefix
            by_cases prior : j < index.val
            · exact first j prior
            · rw [show j = index.val by omega, selected]
              exact fun eq => skipped (Option.some.inj eq)
        · have exhausted : index.val = arguments.val.length := by scalar_tac
          rw [WP.spec_ok]
          refine SeedEffect.ignored (.inr (.inr ?_))
          intro seen
          obtain ⟨j, present⟩ := List.mem_iff_getElem?.mp seen
          exact first j (by rw [exhausted]; exact (List.getElem?_eq_some_iff.mp present).1) present
      · simp
end RwLogVerified.RelationalSeed
