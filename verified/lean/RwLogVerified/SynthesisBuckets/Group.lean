import RwLogVerified.SynthesisBuckets.Check

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisBuckets

open RwLog.Optimized.Synthesis (Table)
open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

def Capacity (e : Error) : Prop :=
  e = .BucketLimit ∨ e = .NodeLimit ∨ e = .WorkLimit

inductive Additions (base : List Node) : List Node → Prop where
  | nil : Additions base []
  | snoc {prior : List Node} {l r : Usize} : Additions base prior →
      l.val < base.length + prior.length → r.val < base.length + prior.length →
      Additions base (prior ++ [.Sum l r])

private theorem insert_absent {slots : Nat} (row : Bucket slots) (prior : Table slots)
    (h : ∀ i < prior.length, ∀ old, prior[i]? = some old → old.results ≠ row.results) :
    insertBucket row prior = prior ++ [row] := by
  induction prior with
  | nil => rfl
  | cons a tail ih =>
    have hn : a.results ≠ row.results := h 0 (by simp) a rfl
    unfold insertBucket
    rw [ite_eq_right (Ne.symm hn)]
    have ht : ∀ i < tail.length, ∀ old, tail[i]? = some old → old.results ≠ row.results := by
      intro i hi old ho
      exact h (i+1) (by simp; omega) old ho
    rw [ih ht]
    rfl

private theorem insert_hit {slots : Nat} (row : Bucket slots) (prior : Table slots)
    (pos : Nat) (old : Bucket slots)
    (h : ∀ i < pos, ∀ found, prior[i]? = some found → found.results ≠ row.results)
    (ho : prior[pos]? = some old) (he : old.results = row.results) :
    insertBucket row prior = prior.set pos (mergeBucket row old) := by
  induction prior generalizing pos with
  | nil => simp at ho
  | cons a tail ih =>
    cases pos with
    | zero =>
      have hr : a = old := Option.some.inj ho
      subst a
      simp [insertBucket, he]
    | succ i =>
      have hn : a.results ≠ row.results := h 0 (by omega) a rfl
      unfold insertBucket
      rw [ite_eq_right hn.symm, List.set_cons_succ]
      congr 1
      apply ih i (fun k hk => h (k+1) (by omega)) ho

private theorem rel_set {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) (i : Nat) {a : A} {b : B} (hab : R a b) :
    List.Forall₂ R (xs.set i a) (ys.set i b) := by
  induction h generalizing i with
  | nil => simp
  | cons head rest ih =>
    cases i with
    | zero => exact .cons hab rest
    | succ i => exact .cons head (ih i)

private theorem TableAt.get_pair {slots : Nat} {base : List Node} {values : List U128}
    {width : Nat} {raw : List RawBucket} {model : Table slots}
    (h : TableAt base values width raw model) {i : Nat} (hi : i < raw.length) :
    ∃ a b, raw[i]? = some a ∧ model[i]? = some b ∧ BucketAt base values width a b := by
  have hm : i < model.length := h.length_eq ▸ hi
  refine ⟨raw[i], model[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hm, ?_⟩
  simpa only [List.get_eq_getElem] using h.get hi hm

private theorem TableAt.keys_valid {slots : Nat} {base : List Node} {values : List U128}
    {width : Nat} {raw : List RawBucket} {model : Table slots}
    (h : TableAt base values width raw model) :
    ∀ row ∈ raw, Span values row.start.val width := by
  induction h with
  | nil => simp
  | cons hw _ ih =>
    intro row hm
    rcases List.mem_cons.1 hm with rfl | ht
    · exact hw.span
    · exact ih row ht

private theorem TableAt.no_earlier {slots : Nat} {base : List Node} {values : List U128}
    {width : Nat} {raw : List RawBucket} {model : Table slots}
    (h : TableAt base values width raw model) {stop : Nat} {source : RawBucket} {row : Bucket slots}
    (hkey : row.results = signature values source.start.val width)
    (hbefore : Before raw values width source.start.val stop) :
    ∀ i < stop, ∀ old, model[i]? = some old → old.results ≠ row.results := by
  intro i hi old ho
  have hb := (List.getElem?_eq_some_iff.1 ho).1
  rw [← h.length_eq] at hb
  obtain ⟨rawRow, symbol, ha, hs, hrow⟩ := h.get_pair hb
  rw [ho] at hs
  cases hs
  rw [hrow.key, hkey]
  exact hbefore i hi rawRow ha

def GroupCheck {slots : Nat} (base : List Node) (values : List U128) (width : Usize)
    (limits : synthesis_buckets.Limits) (model : Table slots) :
    core.result.Result synthesis_buckets.Grouped Error → Prop
  | .Ok result => Additions base result.appended.val ∧
      TableAt (base ++ result.appended.val) values width.val result.buckets.val (groupModel model) ∧
      result.buckets.val.length ≤ limits.buckets.val ∧
      base.length + result.appended.val.length ≤ limits.nodes.val ∧ result.spent.val ≤ limits.work.val
  | .Err error => Capacity error

private structure GroupState {slots : Nat} (base : Slice Node) (input : Slice RawBucket)
    (values : Slice U128) (width : Usize) (limits : synthesis_buckets.Limits) (model : Table slots)
    (state : Vec RawBucket × Vec Node × Usize × Usize) : Prop where
  rowBound : state.1.val.length ≤ limits.buckets.val
  nodeBound : base.val.length + state.2.1.val.length ≤ limits.nodes.val
  cursor : state.2.2.1.val ≤ input.val.length
  credit : state.2.2.2.val ≤ limits.work.val
  adds : Additions base.val state.2.1.val
  groups : TableAt (base.val ++ state.2.1.val) values.val width.val state.1.val
    (groupModel (model.drop state.2.2.1.val))

private theorem group_loop_spec {slots : Nat} (base : Slice Node) (input : Slice RawBucket)
    (values : Slice U128) (width : Usize) (limits : synthesis_buckets.Limits) (model : Table slots)
    (hinput : TableAt base.val values.val width.val input.val model)
    (hcap : base.val.length ≤ limits.nodes.val) (hnodes : limits.nodes.val ≤ maxCells)
    (hrows : limits.buckets.val ≤ maxCells) :
    synthesis_buckets.group_loop base input values width limits.buckets limits.nodes limits.work
      (Vec.new RawBucket) (Vec.new Node) input.len limits.work ⦃ out =>
      GroupCheck base.val values.val width limits model out ⦄ := by
  have hlen := hinput.length_eq
  have hnodeMax := hnodes.trans_lt max_cells_lt
  have hrowMax := hrows.trans_lt max_cells_lt
  unfold synthesis_buckets.group_loop
  apply loop.spec_decr_nat (fun (s : Vec RawBucket × Vec Node × Usize × Usize) => s.2.2.1.val)
    (GroupState base input values width limits model)
  · rintro ⟨buckets, appended, remaining, work⟩ ⟨hbr, hbn, hcur, hw, hadd, hg⟩
    unfold synthesis_buckets.group_loop.body
    dsimp only at hbr hbn hcur hw hadd hg ⊢
    split
    · rename_i hn
      step with charge_spec work as ⟨charged, budget, hc⟩
      cases charged with
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        exact Or.inr (Or.inr hc.1)
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hcharged : budget.val + 1 = work.val := hc
        step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨cursor, hcursor⟩
        have hcurval : cursor.val + 1 = remaining.val := by scalar_tac
        have hin : cursor.val < input.val.length := by omega
        have hmodelIn : cursor.val < model.length := by omega
        step with Slice.index_usize_spec input cursor hin as ⟨next, hnext⟩
        let row := model[cursor.val]
        have hrow : BucketAt base.val values.val width.val next row := by
          simpa only [← hnext, List.get_eq_getElem] using hinput.get hin hmodelIn
        have hmodel : groupModel (model.drop cursor.val) =
            insertBucket row (groupModel (model.drop remaining.val)) := by
          rw [List.drop_eq_getElem_cons hmodelIn, hcurval]
          rfl
        step with check_bucket_spec base values width next as ⟨valid, hv⟩
        cases valid with
        | Err err => exact False.elim (hv.2 ⟨hrow.programs.in_range, hrow.span⟩)
        | Ok _ =>
          simp only [bind_ok]
          have hkeys : ∀ b ∈ buckets.deref.val, Span values.val b.start.val width.val := by
            simpa only [Vec.deref, Vec.val, Slice.from_val] using hg.keys_valid
          step with find_spec buckets.deref values next.start width budget hkeys hrow.span
            as ⟨indexed, rest, hsearch⟩
          obtain ⟨hcredit, hfound⟩ := hsearch
          have hrest : rest.val ≤ limits.work.val := by omega
          cases indexed with
          | Err err =>
            simp only [residual, bind_ok, WP.spec_ok]
            exact Or.inr (Or.inr hfound.1)
          | Ok pos =>
            simp only [bind_ok]
            have hresult : Found buckets.val values.val width.val next.start.val pos := by
              simpa only [Vec.deref, Vec.val, Slice.from_val] using hfound
            have hbpos := hresult.1
            have hbefore := hg.no_earlier hrow.key hresult.2.1
            split
            · rename_i he
              have hlenG := hg.length_eq
              have hpos : pos.val = (groupModel (model.drop remaining.val)).length := by scalar_tac
              split
              · rw [WP.spec_ok]
                exact Or.inl rfl
              · rename_i hnot
                have hpush : buckets.val.length < Usize.max := by omega
                step with Vec.push_spec buckets next hpush as ⟨updated, hupdate⟩
                refine ⟨⟨?_, hbn, hin.le, hrest, hadd, ?_⟩, by omega⟩
                · rw [hupdate]
                  simp only [List.length_append, List.length_singleton]
                  scalar_tac
                · rw [hupdate, hmodel, insert_absent row _ (hpos ▸ hbefore)]
                  exact List.rel_append hg (.cons (hrow.extend appended.val) .nil)
            · rename_i hne
              have hlt : pos.val < buckets.val.length := by scalar_tac
              have hl := hg.length_eq
              have hltModel : pos.val < (groupModel (model.drop remaining.val)).length := by omega
              step with Vec.index_usize_spec buckets pos hlt as ⟨old, hold⟩
              let oldBucket := (groupModel (model.drop remaining.val))[pos.val]
              have holdAt : BucketAt (base.val ++ appended.val) values.val width.val old oldBucket := by
                simpa only [← hold, List.get_eq_getElem] using hg.get hlt hltModel
              obtain ⟨found, hraw, hsig⟩ := hresult.2.2 hlt
              rw [List.getElem?_eq_getElem hlt, ← hold] at hraw
              cases hraw
              have heq : oldBucket.results = row.results := by rw [holdAt.key, hrow.key, hsig]
              step with Usize.add_spec (x := base.len) (y := appended.len) (by scalar_tac)
                as ⟨root, hroot⟩
              have hval : root.val = base.val.length + appended.val.length := by scalar_tac
              split
              · rw [WP.spec_ok]
                exact Or.inr (Or.inl rfl)
              · rename_i hnroot
                have haPush : appended.val.length < Usize.max := by omega
                step with Vec.push_spec appended (.Sum next.root old.root) haPush as ⟨grown, hgrown⟩
                step with Vec.index_mut_usize_spec buckets pos hlt as ⟨_, put, _, hput⟩
                have hNode : (base.val ++ grown.val)[root.val]? = some (.Sum next.root old.root) := by
                  rw [hgrown, ← List.append_assoc, hval, ← List.length_append,
                    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                let replaced : RawBucket := { old with root }
                have hreplace : BucketAt (base.val ++ grown.val) values.val width.val replaced
                    (mergeBucket row oldBucket) := by
                  refine ⟨holdAt.span, holdAt.key, .sum hNode (hrow.programs.extend grown.val) ?_⟩
                  rw [hgrown, ← List.append_assoc]
                  exact holdAt.programs.extend _
                have hext : TableAt (base.val ++ grown.val) values.val width.val buckets.val
                    (groupModel (model.drop remaining.val)) := by
                  rw [hgrown, ← List.append_assoc]
                  exact hg.extend _
                have h_add : Additions base.val grown.val := by
                  rw [hgrown]
                  exact .snoc hadd (by have := hrow.programs.in_range; omega)
                    (by simpa using holdAt.programs.in_range)
                refine ⟨⟨?_, ?_, hin.le, hrest, h_add, ?_⟩, by omega⟩
                · rw [hput, Vec.set_val_eq, List.length_set]
                  exact hbr
                · rw [hgrown]
                  simp only [List.length_append, List.length_singleton]
                  scalar_tac
                · rw [hmodel, insert_hit row _ pos.val oldBucket hbefore (List.getElem?_eq_getElem hltModel) heq,
                    hput, Vec.set_val_eq]
                  exact rel_set hext pos.val hreplace
    · rename_i hz
      have hzero : remaining.val = 0 := by scalar_tac
      step with Usize.sub_spec (x := limits.work) (y := work) hw as ⟨spent, hspent⟩
      have hspent' : spent.val ≤ limits.work.val := by omega
      exact ⟨hadd, by simpa [hzero] using hg, hbr, hbn, hspent'⟩
  · refine ⟨by simp, by simpa using hcap, by scalar_tac, le_rfl, .nil, ?_⟩
    have hdrop : model.drop input.len.val = [] := by
      apply List.drop_eq_nil_of_le
      scalar_tac
    rw [hdrop]
    exact .nil

/-- Merge exact observation vectors. Successful groups use the reference
order and retain each full input program grammar, with only checked
topological additions to the immutable provenance arena. -/
theorem group_spec {slots : Nat} (base : Slice Node) (input : Slice RawBucket)
    (values : Slice U128) (width : Usize) (limits : synthesis_buckets.Limits) (model : Table slots)
    (hinput : TableAt base.val values.val width.val input.val model) :
    synthesis_buckets.group base input values width limits ⦃ out =>
      GroupCheck base.val values.val width limits model out ⦄ := by
  unfold synthesis_buckets.group
  step with check_spec base limits as ⟨checked, hc⟩
  cases checked with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
    exact hc.elim (fun h => Or.inr (Or.inl h)) Or.inl
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact group_loop_spec base input values width limits model hinput hc.1 hc.2.1 hc.2.2

end RwLogVerified.SynthesisBuckets
