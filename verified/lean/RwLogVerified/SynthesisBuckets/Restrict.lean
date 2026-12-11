import RwLogVerified.SynthesisBuckets.Group

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisBuckets

open RwLog.Optimized.Synthesis (Table Observation Syntax behavior behavior_append)
open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

def RestrictCheck {slots : Nat} (base : List Node) (values : List U128) (width wanted : Usize)
    (limits : synthesis_buckets.Limits) (model : Table slots) :
    core.result.Result synthesis_buckets.Restricted Error → Prop
  | .Ok output =>
    Span values wanted.val width.val ∧
    TableAt base values width.val output.buckets.val (model.restrict (signature values wanted.val width.val)) ∧
    output.buckets.val.length ≤ limits.buckets.val ∧ output.spent.val ≤ limits.work.val
  | .Err e => Capacity e ∨ e = .InvalidBucket ∧ ¬Span values wanted.val width.val

private structure RestrictState {slots : Nat} (base : Slice Node) (input : Slice RawBucket)
    (values : Slice U128) (width wanted : Usize) (limits : synthesis_buckets.Limits)
    (model : Table slots) (state : Vec RawBucket × Usize × Usize) : Prop where
  rowBound : state.1.val.length ≤ limits.buckets.val
  cursor : state.2.1.val ≤ input.val.length
  credit : state.2.2.val ≤ limits.work.val
  chosen : TableAt base.val values.val width.val state.1.val
    (Table.restrict (model.take state.2.1.val) (signature values.val wanted.val width.val))

private theorem restrict_loop_spec {slots : Nat} (base : Slice Node) (input : Slice RawBucket)
    (values : Slice U128) (width wanted : Usize) (limits : synthesis_buckets.Limits)
    (model : Table slots) (hinput : TableAt base.val values.val width.val input.val model)
    (hspan : Span values.val wanted.val width.val) (hcap : limits.buckets.val ≤ maxCells) :
    synthesis_buckets.restrict_loop base input values width wanted limits.buckets limits.work
      (Vec.new RawBucket) 0#usize limits.work ⦃ out =>
      RestrictCheck base.val values.val width wanted limits model out ⦄ := by
  have hlen := hinput.length_eq
  have hrowMax := hcap.trans_lt max_cells_lt
  unfold synthesis_buckets.restrict_loop
  apply loop.spec_decr_nat (fun (s : Vec RawBucket × Usize × Usize) => input.val.length - s.2.1.val)
    (RestrictState base input values width wanted limits model)
  · rintro ⟨buckets, position, work⟩ ⟨hbr, hpos, hw, hselected⟩
    unfold synthesis_buckets.restrict_loop.body
    dsimp only at hbr hpos hw hselected ⊢
    split
    · rename_i hlt
      have hin : position.val < input.val.length := by scalar_tac
      have hm : position.val < model.length := by omega
      step with charge_spec work as ⟨charged, budget, hc⟩
      cases charged with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        exact Or.inl (Or.inr (Or.inr hc.1))
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hcharged : budget.val + 1 = work.val := hc
        step with Slice.index_usize_spec input position hin as ⟨row, hrow⟩
        let source := model[position.val]
        let target := signature values.val wanted.val width.val
        have hr : BucketAt base.val values.val width.val row source := by
          simpa only [← hrow, List.get_eq_getElem] using hinput.get hin hm
        step with check_bucket_spec base values width row as ⟨valid, hv⟩
        cases valid with
        | Err err => exact False.elim (hv.2 ⟨hr.programs.in_range, hr.span⟩)
        | Ok _ =>
          simp only [bind_ok]
          step with same_spec values row.start wanted width budget hr.span hspan
            as ⟨matched, rest, hsearch⟩
          obtain ⟨hwork, hmatch⟩ := hsearch
          have hrest : rest.val ≤ limits.work.val := by omega
          cases matched with
          | Err err =>
            simp only [residual, bind_ok, WP.spec_ok]
            exact Or.inl (Or.inr (Or.inr hmatch.1))
          | Ok bit =>
            simp only [bind_ok]
            have hnext : Table.restrict (model.take (position.val + 1)) target =
                Table.restrict (model.take position.val) target ++ Table.restrict [source] target := by
              rw [List.take_succ_eq_append_getElem hm]
              simp only [Table.restrict, List.filter_append, source]
            split
            · rename_i hbit
              have he : source.results = target := hr.key.trans (hmatch.mp hbit)
              split
              · rw [WP.spec_ok]
                exact Or.inl (Or.inl rfl)
              · rename_i hroom
                have hpush : buckets.val.length < Usize.max := by omega
                step with Vec.push_spec buckets row hpush as ⟨pushed, hpush⟩
                step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hinc⟩
                have hnv : next.val = position.val + 1 := by scalar_tac
                have hbound : next.val ≤ input.val.length := by omega
                have hdecr : input.val.length - next.val < input.val.length - position.val := by omega
                refine ⟨⟨?_, hbound, hrest, ?_⟩, hdecr⟩
                · rw [hpush]
                  simp only [List.length_append, List.length_singleton]
                  scalar_tac
                · rw [hpush, hnv, hnext]
                  have heq : Table.restrict [source] target = [source] := by simp [Table.restrict, he]
                  rw [heq]
                  exact List.rel_append hselected (.cons hr .nil)
            · rename_i hbit
              have he : source.results ≠ target := by
                intro heq
                exact hbit (hmatch.mpr (hr.key.symm.trans heq))
              step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hinc⟩
              have hnv : next.val = position.val + 1 := by scalar_tac
              have hbound : next.val ≤ input.val.length := by omega
              have hdecr : input.val.length - next.val < input.val.length - position.val := by omega
              refine ⟨⟨hbr, hbound, hrest, ?_⟩, hdecr⟩
              rw [hnv, hnext]
              have heq : Table.restrict [source] target = [] := by simp [Table.restrict, he]
              rwa [heq, List.append_nil]
    · rename_i hge
      have hdone : position.val = model.length := by scalar_tac
      step with Usize.sub_spec (x := limits.work) (y := work) hw as ⟨spent, hspent⟩
      have hspent' : spent.val ≤ limits.work.val := by omega
      exact ⟨hspan, by simpa [hdone] using hselected, hbr, hspent'⟩
  · exact ⟨by simp, by simp, le_rfl, .nil⟩

/-- Restrict by exact observation values. The input provenance and row order
are preserved, and an out-of-range requested span is rejected. -/
theorem restrict_spec {slots : Nat} (base : Slice Node) (input : Slice RawBucket)
    (values : Slice U128) (width wanted : Usize) (limits : synthesis_buckets.Limits)
    (model : Table slots) (hinput : TableAt base.val values.val width.val input.val model) :
    synthesis_buckets.restrict base input values width wanted limits ⦃ out =>
      RestrictCheck base.val values.val width wanted limits model out ⦄ := by
  unfold synthesis_buckets.restrict
  step with check_spec base limits as ⟨checked, hc⟩
  cases checked with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
    exact Or.inl (hc.elim (fun h => Or.inr (Or.inl h)) Or.inl)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with span_spec values.len wanted width as ⟨valid, hv⟩
    have hspan : valid = true ↔ Span values.val wanted.val width.val := hv
    split
    · rename_i hy
      exact restrict_loop_spec base input values width wanted limits model hinput (hspan.mp hy) hc.2.2
    · rename_i hn
      rw [WP.spec_ok]
      exact Or.inr ⟨rfl, fun hs => hn (hspan.mpr hs)⟩

/-- Grouping does not alter the exact source-facing relation for any signature
and program, including distinct syntax at one signature. -/
theorem group_exact {slots : Nat} {observations : List (Observation slots)} {allowed : Syntax slots → Prop}
    {input : Table slots} (h : input.Exact observations allowed) : (groupModel input).Exact observations allowed := by
  intro k p
  rw [group_realizes, Table.realizes_group, h]

/-- If the caller supplies checked extended vectors on the original
provenance, regrouping refines the old classes by exactly those observations. -/
theorem group_extended {slots : Nat} {before added : List (Observation slots)}
    {allowed : Syntax slots → Prop} {old fresh : Table slots}
    (hOld : old.Exact before allowed) (hFresh : fresh.Exact (before ++ added) allowed)
    (key : List Nat) (program : Syntax slots) :
    (groupModel fresh).Realizes key program ↔
      ∃ prior, old.Realizes prior program ∧ key = prior ++ behavior added program := by
  rw [group_exact hFresh, behavior_append]
  constructor
  · rintro ⟨hp, he⟩
    exact ⟨_, (hOld _ _).mpr ⟨hp, rfl⟩, he⟩
  · rintro ⟨prior, hp, he⟩
    obtain ⟨ha, rfl⟩ := (hOld _ _).mp hp
    exact ⟨ha, he⟩

end RwLogVerified.SynthesisBuckets
