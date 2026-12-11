import RwLogVerified.SparseGuarded

/-! Bounded service of the sparse closure keeps its exact prefix and cursor.
The paid counters are additive across calls to `advance`. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core
open RwLogVerified.FiniteClosure
open RwLog.Optimized.SparseJoin (Side count count_separated Separated)

namespace RwLogVerified.SparseGuarded

def StartAt (vertices capacity : Nat) (seeds guards : List Fact) : guarded_closure.sparse.Start → Prop
  | .Ready table => HasCapacity vertices capacity ∧ TableAt vertices seeds guards table ∧
      table.pivot.val = 0 ∧ table.reverse = false ∧ table.offset.val = 0
  | .InvalidVertex => HasCapacity vertices capacity ∧
      ¬ ((∀ p ∈ seeds, Within vertices p) ∧ ∀ p ∈ guards, Within vertices p)
  | .CapacityLimit => ¬ HasCapacity vertices capacity

theorem start_spec (vertices : Usize) (seeds guards : Slice Fact) (capacity : Usize) :
    guarded_closure.sparse.Table.start vertices seeds guards capacity ⦃
      StartAt vertices.val capacity.val seeds.val guards.val ⦄ := by
  unfold guarded_closure.sparse.Table.start
  step with RwLogVerified.GuardedClosure.start_spec vertices seeds guards capacity as ⟨base, hBase⟩
  cases base with
  | InvalidVertex => exact (WP.spec_ok _).2 hBase
  | CapacityLimit => exact (WP.spec_ok _).2 hBase
  | Ready dense =>
    rcases hBase with ⟨hCap, hd, _, _⟩
    have hRows := empty_rows_spec vertices .start
    step with WP.spec_mono hRows (fun rows h =>
      (show IndexAt vertices.val .start [] rows.val ∧ IndexAt vertices.val .finish [] rows.val from by
        refine ⟨h, ⟨h.size, fun key hk => ?_⟩⟩
        simpa [RwLog.Optimized.SparseJoin.indices] using h.exactRow key hk))
      as ⟨rows, hStart, hEnd⟩
    refine ⟨hCap, ⟨rfl, hd.mask, hd.worklist, by simp, by simp, ?_, hd.sound, hd.seeded, ?_, ?_⟩,
      rfl, rfl, rfl⟩
    · intro side
      cases side
      · exact hStart
      · exact hEnd
    · simp [Closed, processed]
    · intro pivot hPivot
      refine ⟨by simp, fun side => ?_⟩
      cases side <;> simp [RowClosed, visited]

private structure LoopAt (vertices : Nat) (seeds guards : List Fact) (before : NativeTable)
    (limit : Nat) (state : NativeTable × Usize × Usize) : Prop where
  table : TableAt vertices seeds guards state.1
  guard_eq : state.1.guard = before.guard
  published : before.queue.val <+: state.1.queue.val
  pivot_mono : before.pivot.val ≤ state.1.pivot.val
  room : state.2.1.val ≤ limit
  candidate_bound : state.2.2.val ≤ state.2.1.val
  paid : actionCharge state.1 = actionCharge before + state.2.1.val
  counted : candidateCharge state.1 = candidateCharge before + state.2.2.val

private theorem increment_candidate (attempted : Bool) (candidates : Usize)
    (hRoom : candidates.val < Usize.max) :
    (if attempted then candidates + 1#usize else ok candidates) ⦃ out =>
      out.val = candidates.val + (if attempted then 1 else 0) ⦄ := by
  cases attempted
  · simp [WP.spec_ok]
  · simp only [↓reduceIte]
    step with Usize.add_spec (x := candidates) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
    scalar_tac

private theorem advance_loop_spec {vertices : Nat} {seeds guards : List Fact}
    (before : NativeTable) (limit actions candidates : Usize)
    (h : LoopAt vertices seeds guards before limit.val (before, actions, candidates)) :
    before.advance_loop limit actions candidates ⦃ out =>
      LoopAt vertices seeds guards before limit.val out ∧
      (out.2.1.val = limit.val ∨ out.1.pivot.val = out.1.queue.val.length) ⦄ := by
  unfold guarded_closure.sparse.Table.advance_loop
  apply loop.spec_decr_nat (fun state : NativeTable × Usize × Usize => limit.val - state.2.1.val)
    (LoopAt vertices seeds guards before limit.val)
  · rintro ⟨table, used, found⟩ ht
    unfold guarded_closure.sparse.Table.advance_loop.body
    dsimp only
    split
    · have hCount : used.val < limit.val := by scalar_tac
      split
      · have hPivot : table.pivot.val < table.queue.val.length := by scalar_tac
        step with process_spec table ht.table hPivot as ⟨after, attempted, hp⟩
        have hf : found.val < Usize.max := by
          have hl := ht.candidate_bound
          scalar_tac
        step with increment_candidate attempted found hf as ⟨newFound, hNewFound⟩
        step with Usize.add_spec (x := used) (y := 1#usize) (by scalar_tac) as ⟨newUsed, hNewUsed⟩
        have hc : newUsed.val = used.val + 1 := by scalar_tac
        have hf' : (if attempted then 1 else 0 : Nat) ≤ 1 := by split <;> omega
        have hp' := ht.paid
        have hFound := ht.counted
        have hOld : found.val ≤ used.val := ht.candidate_bound
        have hPay := hp.actions
        have hCounted := hp.candidates
        refine ⟨⟨hp.table, hp.guard_eq.trans ht.guard_eq, ht.published.trans hp.published,
          ht.pivot_mono.trans hp.pivot_mono, ?_, ?_, ?_, ?_⟩, ?_⟩
        · change newUsed.val ≤ limit.val
          omega
        · change newFound.val ≤ newUsed.val
          omega
        · change actionCharge after = actionCharge before + newUsed.val
          rw [hPay, hp', hc, Nat.add_assoc]
        · change candidateCharge after = candidateCharge before + newFound.val
          rw [hCounted, hFound, hNewFound, Nat.add_assoc]
        · omega
      · have hb := ht.table.bound
        exact (WP.spec_ok _).2 ⟨ht, Or.inr (by scalar_tac)⟩
    · have hRoom := ht.room
      exact (WP.spec_ok _).2 ⟨ht, Or.inl (by scalar_tac)⟩
  · exact h

structure ProgressAt (vertices : Nat) (seeds guards : List Fact) (before : NativeTable)
    (limit : Nat) (out : guarded_closure.sparse.Progress) : Prop where
  table : TableAt vertices seeds guards out.table
  guard_eq : out.table.guard = before.guard
  published : before.queue.val <+: out.table.queue.val
  work : out.candidates.val ≤ out.actions.val ∧ out.actions.val ≤ limit
  paid : actionCharge out.table = actionCharge before + out.actions.val
  counted : candidateCharge out.table = candidateCharge before + out.candidates.val
  complete : out.complete = true ↔ out.table.pivot.val = out.table.queue.val.length
  paused : out.complete = false → out.actions.val = limit

theorem advance_spec {vertices : Nat} {seeds guards : List Fact}
    (before : NativeTable) (limit : Usize) (h : TableAt vertices seeds guards before) :
    before.advance limit ⦃ ProgressAt vertices seeds guards before limit.val ⦄ := by
  unfold guarded_closure.sparse.Table.advance
  step with advance_loop_spec before limit 0#usize 0#usize
    (⟨h, rfl, ⟨[], List.append_nil _⟩, le_rfl, by simp, by simp, by simp, by simp⟩)
    as ⟨after, used, found, hAfter, hStop⟩
  have hCheck : decide (after.pivot = after.queue.len) = true ↔ after.pivot.val = after.queue.val.length := by
    rw [decide_eq_true_eq]
    exact ⟨fun he => by scalar_tac, fun hv => UScalar.eq_of_val_eq (by scalar_tac)⟩
  refine ⟨hAfter.table, hAfter.guard_eq, hAfter.published, ⟨hAfter.candidate_bound, hAfter.room⟩,
    hAfter.paid, hAfter.counted, hCheck, ?_⟩
  intro hClosed
  refine hStop.resolve_right ?_
  intro hEq
  change decide (after.pivot = after.queue.len) = false at hClosed
  rw [hCheck.mpr hEq] at hClosed
  contradiction

theorem published_spec (table : NativeTable) :
    table.published ⦃ out => out.val = table.queue.val ⦄ := by
  rw [guarded_closure.sparse.Table.published, WP.spec_ok]
  simp [Vec.deref]

theorem ProgressAt.exact {vertices limit : Nat} {seeds guards : List Fact}
    {before : NativeTable} {out : guarded_closure.sparse.Progress}
    (h : ProgressAt vertices seeds guards before limit out) (complete : out.complete = true) (pair : Fact) :
    pair ∈ out.table.queue.val ↔ GuardedClosure.Reach seeds guards pair := h.table.exact (h.complete.mp complete) pair


theorem ProgressAt.complete_charges {vertices limit : Nat} {seeds guards : List Fact}
    {before : NativeTable} {out : guarded_closure.sparse.Progress}
    (h : ProgressAt vertices seeds guards before limit out) (hComplete : out.complete = true) :
    candidateCharge before + out.candidates.val = count true out.table.queue.val ∧
    actionCharge before + out.actions.val = count false out.table.queue.val + 2 * out.table.queue.val.length := by
  have he := h.complete.mp hComplete
  have hr := (h.table.ended he).1
  have hGet : out.table.queue.val[out.table.pivot.val]? = none := List.getElem?_eq_none (by omega)
  have hScanned : scanned out.table = 0 := by simp only [scanned, hGet]
  refine ⟨?_, ?_⟩
  · rw [← h.counted]
    simp [candidateCharge, processed, hScanned, he]
  · rw [← h.paid]
    simp [actionCharge, processed, hScanned, he, hr]

theorem charges_at_start {table : NativeTable} (hp : table.pivot.val = 0)
    (hr : table.reverse = false) (ho : table.offset.val = 0) :
    candidateCharge table = 0 ∧ actionCharge table = 0 := by
  have hs : scanned table = 0 := by
    unfold scanned
    split <;> simp [hr, ho]
  simp [candidateCharge, actionCharge, processed, hp, hr, hs]

private theorem separated_reach {seeds guards : List Fact} (h : Separated seeds) {pair : Fact}
    (hn : GuardedClosure.Reach seeds guards pair) : pair ∈ seeds := by
  induction hn with
  | seed hs => exact hs
  | @join x y z _ _ _ hl hr => exact False.elim (h (x, y) hl (y, z) hr rfl)

theorem ProgressAt.separated_work {vertices limit : Nat} {seeds guards : List Fact}
    {before : NativeTable} {out : guarded_closure.sparse.Progress}
    (h : ProgressAt vertices seeds guards before limit out)
    (hComplete : out.complete = true) (hSeparated : Separated seeds) (hUnique : seeds.Nodup)
    (hStart : candidateCharge before = 0 ∧ actionCharge before = 0) :
    out.candidates.val = 0 ∧ out.actions.val = 2 * seeds.length := by
  have hs (pair : Fact) : pair ∈ out.table.queue.val ↔ pair ∈ seeds :=
    ⟨fun hp => separated_reach hSeparated (h.table.sound pair hp), h.table.seeded pair⟩
  have hq : Separated out.table.queue.val :=
    fun l hl r hr => hSeparated l ((hs l).mp hl) r ((hs r).mp hr)
  have he : out.table.queue.val.toFinset = seeds.toFinset := by
    ext pair
    simpa using hs pair
  have hLen : out.table.queue.val.length = seeds.length := by
    rw [← List.toFinset_card_of_nodup h.table.queue.unique, he, List.toFinset_card_of_nodup hUnique]
  have hPaid := h.complete_charges hComplete
  rw [count_separated true _ hq, count_separated false _ hq, hStart.1, hStart.2, hLen] at hPaid
  simpa using hPaid


private theorem TableAt.separated_queue {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (hSeparated : Separated seeds) :
    Separated table.queue.val := by
  intro left hl right hr
  exact hSeparated left (separated_reach hSeparated (h.sound left hl))
    right (separated_reach hSeparated (h.sound right hr))

private theorem TableAt.separated_row {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (hSeparated : Separated seeds) (side : Side)
    {pivot : Fact} (hPivot : table.queue.val[table.pivot.val]? = some pivot) :
    row table side pivot = [] := by
  have hBound := h.queue.bounded pivot (List.mem_of_getElem? hPivot)
  cases he : row table side pivot with
  | nil => rfl
  | cons index rest =>
    have hIndex : index ∈ row table side pivot := he.symm ▸ List.mem_cons_self ..
    obtain ⟨_, partner, _, hPartner, hKey⟩ := h.partner side hBound hIndex
    have hs := h.separated_queue hSeparated
    cases side
    · exact (hs pivot (List.mem_of_getElem? hPivot) partner (List.mem_of_getElem? hPartner) hKey.symm).elim
    · exact (hs partner (List.mem_of_getElem? hPartner) pivot (List.mem_of_getElem? hPivot) hKey).elim

private theorem TableAt.separated_open_charge {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (hSeparated : Separated seeds)
    (hUnique : seeds.Nodup) (hOpen : table.pivot.val < table.queue.val.length) :
    actionCharge table < 2 * seeds.length := by
  have he : table.queue.val.toFinset = seeds.toFinset := by
    ext pair
    simpa only [List.mem_toFinset] using
      (show pair ∈ table.queue.val ↔ pair ∈ seeds from
        ⟨fun hp => separated_reach hSeparated (h.sound pair hp), h.seeded pair⟩)
  have hLen : table.queue.val.length = seeds.length := by
    rw [← List.toFinset_card_of_nodup h.queue.unique, he, List.toFinset_card_of_nodup hUnique]
  have hs : Separated (processed table) := by
    intro l hl r hr
    exact h.separated_queue hSeparated l ((List.take_sublist ..).subset hl) r ((List.take_sublist ..).subset hr)
  let pivot := table.queue.val[table.pivot.val]
  have hGet : table.queue.val[table.pivot.val]? = some pivot :=
    List.getElem?_eq_some_iff.mpr ⟨hOpen, rfl⟩
  have hRows (side : Side) := h.separated_row hSeparated side hGet
  have hOffset := (h.active pivot hGet).offset
  rw [hRows, List.length_nil] at hOffset
  simp only [actionCharge, scanned, count_separated false _ hs, hGet, hRows .start, List.length_nil]
  cases table.reverse <;> simp <;> omega

/-- The separated family closes after two administrative actions per distinct
seed, for any cap that covers those actions. No candidate requires an inspection. -/
theorem advance_separated {vertices : Nat} {seeds guards : List Fact}
    (before : NativeTable) (limit : Usize) (h : TableAt vertices seeds guards before)
    (hSeparated : Separated seeds) (hUnique : seeds.Nodup)
    (hStart : candidateCharge before = 0 ∧ actionCharge before = 0)
    (hFuel : 2 * seeds.length ≤ limit.val) :
    before.advance limit ⦃ out => ProgressAt vertices seeds guards before limit.val out ∧
      out.complete = true ∧ out.candidates.val = 0 ∧ out.actions.val = 2 * seeds.length ⦄ := by
  refine WP.spec_mono (advance_spec before limit h) fun out hp => ⟨hp, ?_⟩
  have hd : out.complete = true := by
    cases he : out.complete with
    | true => rfl
    | false =>
      have hOpen : out.table.pivot.val < out.table.queue.val.length := by
        apply lt_of_le_of_ne hp.table.bound
        intro he'
        rw [hp.complete.mpr he'] at he
        contradiction
      have hCost := hp.table.separated_open_charge hSeparated hUnique hOpen
      have hUsed := hp.paused he
      have hPaid := hp.paid
      have hZero := hStart.2
      omega
  exact ⟨hd, hp.separated_work hd hSeparated hUnique hStart⟩

/-- Worst-case fuel for an initially empty scheduler, including administrative
actions. Sparsity is measured separately by the exact charges. -/
def totalBound (queueBound : Nat) : Nat := queueBound * queueBound + 2 * queueBound

private theorem TableAt.open_charge_lt {vertices : Nat} {seeds guards : List Fact} {table : NativeTable}
    (h : TableAt vertices seeds guards table) (hp : table.pivot.val < table.queue.val.length) :
    actionCharge table < totalBound (vertices * vertices) := by
  have hFacts : (processed table).length = table.pivot.val := by simp [processed, Nat.min_eq_left hp.le]
  have hQueue := h.queue.length_le
  let pivot := table.queue.val[table.pivot.val]
  have hGet : table.queue.val[table.pivot.val]? = some pivot := List.getElem?_eq_some_iff.mpr ⟨hp, rfl⟩
  have hPivot := h.queue.bounded pivot (List.getElem_mem hp)
  have hStart : (row table .start pivot).length ≤ table.pivot.val :=
    ((h.index .start).row_length hPivot.2).trans_le
      ((RwLog.Optimized.SparseJoin.indices_length_le .start (processed table) pivot.2).trans_eq hFacts)
  have hEnd : (row table .finish pivot).length ≤ table.pivot.val :=
    ((h.index .finish).row_length hPivot.1).trans_le
      ((RwLog.Optimized.SparseJoin.indices_length_le .finish (processed table) pivot.1).trans_eq hFacts)
  have hCount := RwLog.Optimized.SparseJoin.count_le_square false (processed table)
  rw [hFacts] at hCount
  have hOffset := (h.active pivot hGet).offset
  have hNext : table.pivot.val + 1 ≤ vertices * vertices := by omega
  have hSquare := Nat.mul_le_mul hNext hNext
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hSquare
  rw [actionCharge, scanned, hGet, totalBound]
  cases hRev : table.reverse <;> simp [currentSide, hRev] at hOffset ⊢ <;> omega

theorem advance_enough {vertices : Nat} {seeds guards : List Fact}
    (before : NativeTable) (limit : Usize) (h : TableAt vertices seeds guards before)
    (hFuel : totalBound (vertices * vertices) ≤ actionCharge before + limit.val) :
    before.advance limit ⦃ out => ProgressAt vertices seeds guards before limit.val out ∧ out.complete = true ⦄ := by
  refine WP.spec_mono (advance_spec before limit h) fun out hp => ⟨hp, ?_⟩
  cases hd : out.complete with
  | true => rfl
  | false =>
    have hOpen : out.table.pivot.val < out.table.queue.val.length := by
      apply lt_of_le_of_ne hp.table.bound
      intro he
      rw [hp.complete.mpr he] at hd
      contradiction
    have hBound := hp.table.open_charge_lt hOpen
    have hUsed := hp.paused hd
    have hPaid := hp.paid
    omega

end RwLogVerified.SparseGuarded
