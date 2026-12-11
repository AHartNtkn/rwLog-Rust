import RwlogAgenda.Funs

/-! Refinement of the candidate cursors consumed by the shared Rust agenda. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda

namespace RwLogVerified.RuntimeJoinCursor

abbrev Interval := candidates.Interval
abbrev Cursor := candidates.Cursor

def window (rows : List Usize) (first last : Nat) : List Nat :=
  ((rows.take last).drop first).map UScalar.val

def bucket (rows : List Usize) (range : Interval) : List Nat :=
  window rows range.next.val range.end.val

def remaining (same openRows : List Usize) : Cursor → List Nat
  | .All rows => List.range' rows.next.val (rows.end.val - rows.next.val)
  | .Matching a b => bucket same a ++ bucket openRows b

def captures : Cursor → Nat × Option Nat
  | .All rows => (rows.end.val, none)
  | .Matching a b => (a.end.val, some b.end.val)

def valid (same openRows : List Usize) : Cursor → Prop
  | .All rows => rows.next.val ≤ rows.end.val
  | .Matching a b =>
    a.next.val ≤ a.end.val ∧ a.end.val ≤ same.length ∧
    b.next.val ≤ b.end.val ∧ b.end.val ≤ openRows.length ∧
    List.Disjoint (bucket same a) (bucket openRows b)

def StepAt (same openRows : List Usize) (cursor : Cursor) : candidates.Next → Prop
  | .Invalid => False
  | .Finished => remaining same openRows cursor = []
  | .Row index after => valid same openRows after ∧ captures after = captures cursor ∧
      (remaining same openRows cursor).Perm (index.val :: remaining same openRows after)

theorem freeze_all_spec (limit : Usize) :
    candidates.freeze_all limit ⦃ out =>
      out.cursor = .All ⟨0#usize, limit⟩ ∧ out.count = limit ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, rfl⟩

theorem freeze_matching_spec (same openRows limit : Usize) :
    candidates.freeze_matching same openRows limit ⦃ out =>
      match out with
      | none => limit.val < same.val + openRows.val
      | some frozen =>
        frozen.cursor = .Matching ⟨0#usize, same⟩ ⟨0#usize, openRows⟩ ∧
        frozen.count.val = same.val + openRows.val ∧ frozen.count.val ≤ limit.val ⦄ := by
  unfold candidates.freeze_matching
  simp only [lift, Std.bind_ok]
  have checked := Usize.checked_add_bv_spec same openRows
  cases added : same.checked_add openRows with
  | none =>
    rw [added] at checked
    rw [WP.spec_ok]
    scalar_tac
  | some count =>
    rw [added] at checked
    have total : count.val = same.val + openRows.val := checked.2.1
    change (if count > limit then _ else _) ⦃ _ => _ ⦄
    split
    · rw [WP.spec_ok]
      scalar_tac
    · rw [WP.spec_ok]
      exact ⟨rfl, total, by scalar_tac⟩

private theorem window_length (rows : List Usize) (next endAt : Nat) (fits : endAt ≤ rows.length) :
    (window rows next endAt).length = endAt - next := by
  simp [window, Nat.min_eq_left fits]

private theorem window_read (rows : List Usize) (next endAt : Nat)
    (within : next < endAt) (fits : endAt ≤ rows.length) :
    window rows next endAt = (rows[next]'(Nat.lt_of_lt_of_le within fits)).val ::
      window rows (next + 1) endAt := by
  have taken : next < (rows.take endAt).length := by simp [Nat.min_eq_left fits]; omega
  unfold window
  rw [List.drop_eq_getElem_cons taken]
  simp

private theorem window_exhausted (rows : List Usize) (next endAt : Nat)
    (exhausted : endAt ≤ next) :
    window rows next endAt = [] := by
  simp [window, exhausted]

private def HeadAt (rows : List Usize) (range : Interval) : Option Usize → Prop
  | none => range.end.val ≤ range.next.val ∧ bucket rows range = []
  | some index =>
    range.next.val < range.end.val ∧
    bucket rows range = index.val :: window rows (range.next.val + 1) range.end.val

private theorem head_spec (rows : Slice Usize) (range : Interval) (fits : range.end.val ≤ rows.val.length) :
    candidates.head rows range ⦃ out => HeadAt rows.val range out ⦄ := by
  unfold candidates.head
  split
  · have within : range.next.val < range.end.val := by scalar_tac
    step with Slice.index_usize_spec rows range.next (Nat.lt_of_lt_of_le within fits) as ⟨index, read⟩
    exact ⟨within, by rw [read]; exact window_read _ _ _ within fits⟩
  · have closed : range.end.val ≤ range.next.val := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨closed, window_exhausted _ _ _ closed⟩

private theorem advance_same (sameRows openRows : Slice Usize) (same opened : Interval) (index : Usize)
    (safe : valid sameRows.val openRows.val (.Matching same opened))
    (chosen : HeadAt sameRows.val same (some index)) :
    (do
      let next ← same.next + 1#usize
      ok (candidates.Next.Row index (.Matching { same with next } opened))) ⦃ out =>
      StepAt sameRows.val openRows.val (.Matching same opened) out ⦄ := by
  obtain ⟨_, sameBound, openOrder, openBound, separate⟩ := safe
  obtain ⟨within, reads⟩ := chosen
  step with Usize.add_spec (x := same.next) (y := 1#usize) (by scalar_tac) as ⟨after, consumed⟩
  have later : bucket sameRows.val { same with next := after } =
      window sameRows.val (same.next.val + 1) same.end.val := by simp [bucket, consumed]
  refine ⟨⟨by scalar_tac, sameBound, openOrder, openBound, ?_⟩, rfl, ?_⟩
  · intro item member opposite
    exact separate (by rw [reads]; exact List.mem_cons_of_mem _ (later ▸ member)) opposite
  · simp only [remaining, reads, later, List.cons_append]
    exact List.Perm.refl _

private theorem advance_open (sameRows openRows : Slice Usize) (same opened : Interval) (index : Usize)
    (safe : valid sameRows.val openRows.val (.Matching same opened))
    (chosen : HeadAt openRows.val opened (some index)) :
    (do
      let next ← opened.next + 1#usize
      ok (candidates.Next.Row index (.Matching same { opened with next }))) ⦃ out =>
      StepAt sameRows.val openRows.val (.Matching same opened) out ⦄ := by
  obtain ⟨sameOrder, sameBound, _, openBound, separate⟩ := safe
  obtain ⟨within, reads⟩ := chosen
  step with Usize.add_spec (x := opened.next) (y := 1#usize) (by scalar_tac) as ⟨after, consumed⟩
  have later : bucket openRows.val { opened with next := after } =
      window openRows.val (opened.next.val + 1) opened.end.val := by simp [bucket, consumed]
  refine ⟨⟨sameOrder, sameBound, by scalar_tac, openBound, ?_⟩, rfl, ?_⟩
  · intro item sameMember openMember
    exact separate sameMember (by rw [reads]; exact List.mem_cons_of_mem _ (later ▸ openMember))
  · simp only [remaining, reads, later]
    exact List.perm_middle

/-- Every live index step removes exactly its one emitted candidate.
The interval ends never change, so the obligation stays attached to its arrival. -/
theorem step_spec (cursor : Cursor) (sameRows openRows : Slice Usize)
    (safe : valid sameRows.val openRows.val cursor) :
    candidates.step cursor sameRows openRows ⦃ out => StepAt sameRows.val openRows.val cursor out ⦄ := by
  cases cursor with
  | All range =>
    change (if range.next > range.end then _ else _) ⦃
      out => StepAt sameRows.val openRows.val (.All range) out ⦄
    change range.next.val ≤ range.end.val at safe
    split
    · exact False.elim (by scalar_tac)
    · split
      · rename_i finished
        have equal : range.next.val = range.end.val := congrArg UScalar.val finished
        rw [WP.spec_ok]
        simp [StepAt, remaining, equal]
      · have unread : range.next.val < range.end.val := by scalar_tac
        step with Usize.add_spec (x := range.next) (y := 1#usize) (by scalar_tac) as ⟨after, consumed⟩
        have length : range.end.val - range.next.val = (range.end.val - (range.next.val + 1)) + 1 := by omega
        refine ⟨by change after.val ≤ range.end.val; omega, rfl, ?_⟩
        simp only [remaining, length, List.range'_succ, consumed]
        exact List.Perm.refl _
  | Matching same opened =>
    obtain ⟨sOrder, sBound, oOrder, oBound, disjoint⟩ := safe
    have sOrdered : ¬same.next > same.end := by scalar_tac
    have sFits : ¬same.end > Slice.len sameRows := by scalar_tac
    have oOrdered : ¬opened.next > opened.end := by scalar_tac
    have oFits : ¬opened.end > Slice.len openRows := by scalar_tac
    simp only [candidates.step, ite_eq_right sOrdered, ite_eq_right sFits,
      ite_eq_right oOrdered, ite_eq_right oFits]
    step with head_spec sameRows same sBound as ⟨a, left⟩
    step with head_spec openRows opened oBound as ⟨b, right⟩
    have safe : valid sameRows.val openRows.val (.Matching same opened) :=
      ⟨sOrder, sBound, oOrder, oBound, disjoint⟩
    cases a with
    | none =>
      cases b with
      | none =>
        rw [WP.spec_ok]
        simp [StepAt, remaining, left.2, right.2]
      | some index => exact advance_open sameRows openRows same opened index safe right
    | some a =>
      cases b with
      | none => exact advance_same sameRows openRows same opened a safe left
      | some b =>
        change (if a = b then _ else _) ⦃
          out => StepAt sameRows.val openRows.val (.Matching same opened) out ⦄
        split
        · rename_i equal
          have fromSame : a.val ∈ bucket sameRows.val same := by simp [left.2]
          have fromOpen : a.val ∈ bucket openRows.val opened := by simp [right.2, equal]
          exact False.elim (disjoint fromSame fromOpen)
        · split
          · exact advance_same sameRows openRows same opened a safe left
          · exact advance_open sameRows openRows same opened b safe right

theorem empty_spec (cursor : Cursor) (same openRows : List Usize) (safe : valid same openRows cursor) :
    candidates.is_empty cursor ⦃ result => result = true ↔ remaining same openRows cursor = [] ⦄ := by
  cases cursor with
  | All range =>
    simp only [candidates.is_empty, WP.spec_ok, decide_eq_true_eq, remaining, ← List.length_eq_zero_iff,
      List.length_range']
    change range.next.val ≤ range.end.val at safe
    scalar_tac
  | Matching a b =>
    obtain ⟨aOrder, aFits, bOrder, bFits, _⟩ := safe
    have shape : remaining same openRows (.Matching a b) = [] ↔
        a.next.val = a.end.val ∧ b.next.val = b.end.val := by
      simp only [remaining, ← List.length_eq_zero_iff, List.length_append, bucket,
        window_length _ _ _ aFits, window_length _ _ _ bFits]
      omega
    simp only [candidates.is_empty, shape]
    split
    · rw [WP.spec_ok]
      scalar_tac
    · rw [WP.spec_ok]
      scalar_tac

def AppendAt (initial : List Usize) (row : Usize) (out : Bool × Vec Usize) : Prop :=
  if out.1 then out.2.val = initial ++ [row] ∧
      (∀ last, initial.getLast? = some last → last.val < row.val)
  else out.2.val = initial ∧
    (initial.length = Usize.max ∨ ∃ last, initial.getLast? = some last ∧ row.val ≤ last.val)

/-- A bucket append checks the prior end, writes one index, and preserves
every earlier cell. A refusal leaves the vector's contents unchanged. -/
theorem append_index_spec (prior : Vec Usize) (index : Usize) :
    candidates.append_index prior index ⦃ out => AppendAt prior.val index out ⦄ := by
  unfold candidates.append_index
  change (if Vec.len prior = core.num.Usize.MAX then _ else _) ⦃ _ => _ ⦄
  split
  · rename_i full
    rw [WP.spec_ok]
    exact ⟨rfl, Or.inl (congrArg UScalar.val full)⟩
  · rename_i hasRoom
    have room : prior.val.length < Usize.max := by
      have size := prior.property
      have strict : prior.val.length ≠ Usize.max :=
        fun eq => hasRoom (UScalar.val_eq_imp _ _ eq)
      omega
    split
    · have nonempty : 0 < prior.val.length := by scalar_tac
      step with Usize.sub_spec (x := Vec.len prior) (y := 1#usize) (by scalar_tac) as ⟨back, offset⟩
      have inBounds : back.val < prior.val.length := by scalar_tac
      step with Vec.index_usize_spec prior back inBounds as ⟨last, peek⟩
      have final : prior.val.getLast? = some last := by
        rw [List.getLast?_eq_getElem?]
        have beforeLast : back.val = prior.val.length - 1 := by scalar_tac
        rw [← beforeLast]
        exact List.getElem?_eq_some_iff.mpr ⟨inBounds, peek.symm⟩
      split
      · rw [WP.spec_ok]
        exact ⟨rfl, Or.inr ⟨last, final, by scalar_tac⟩⟩
      · step with Vec.push_spec prior index room as ⟨after, appended⟩
        refine ⟨appended, ?_⟩
        intro observed equality
        have same : last = observed := Option.some.inj (final.symm.trans equality)
        subst observed
        scalar_tac
    · have empty : prior.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
      step with Vec.push_spec prior index room as ⟨after, appended⟩
      exact ⟨appended, by simp [empty]⟩

private theorem window_appended (rows added : List Usize) (first last : Nat)
    (within : last ≤ rows.length) :
    window (rows ++ added) first last = window rows first last := by
  simp only [window, List.take_append_of_le_length within]

/-- Later reader arrivals append behind the captured bounds. They do
not create new members for any outstanding join cursor. -/
theorem append_frame (same openRows laterSame laterOpen : List Usize) (cursor : Cursor)
    (safe : valid same openRows cursor) :
    valid (same ++ laterSame) (openRows ++ laterOpen) cursor ∧
      remaining (same ++ laterSame) (openRows ++ laterOpen) cursor = remaining same openRows cursor := by
  cases cursor with
  | All range => exact ⟨safe, rfl⟩
  | Matching a b =>
    obtain ⟨aOrder, aFits, bOrder, bFits, disjoint⟩ := safe
    have aSame : bucket (same ++ laterSame) a = bucket same a := window_appended _ _ _ _ aFits
    have bSame : bucket (openRows ++ laterOpen) b = bucket openRows b := window_appended _ _ _ _ bFits
    refine ⟨⟨aOrder, by simp; omega, bOrder, by simp; omega, ?_⟩, ?_⟩
    · rw [aSame, bSame]
      exact disjoint
    · simp only [remaining, aSame, bSame]

def roomAt (same openRows : List Usize) (captured : Nat × Option Nat) : Prop :=
  match captured.2 with
  | none => True
  | some b => captured.1 ≤ same.length ∧ b ≤ openRows.length

private theorem capture_fits {same openRows : List Usize} {cursor : Cursor}
    (safe : valid same openRows cursor) : roomAt same openRows (captures cursor) := by
  cases cursor with
  | All range => exact trivial
  | Matching a b => exact ⟨safe.2.1, safe.2.2.2.1⟩

private theorem restore_frame (same openRows laterSame laterOpen : List Usize) (cursor : Cursor)
    (fits : roomAt same openRows (captures cursor))
    (validGrown : valid (same ++ laterSame) (openRows ++ laterOpen) cursor) :
    valid same openRows cursor ∧
      remaining (same ++ laterSame) (openRows ++ laterOpen) cursor = remaining same openRows cursor := by
  cases cursor with
  | All range => exact ⟨validGrown, rfl⟩
  | Matching a b =>
    obtain ⟨aFits, bFits⟩ := fits
    obtain ⟨aOrder, _, bOrder, _, disjoint⟩ := validGrown
    have aSame : bucket (same ++ laterSame) a = bucket same a := window_appended _ _ _ _ aFits
    have bSame : bucket (openRows ++ laterOpen) b = bucket openRows b := window_appended _ _ _ _ bFits
    refine ⟨⟨aOrder, aFits, bOrder, bFits, ?_⟩, ?_⟩
    · rw [aSame, bSame] at disjoint
      exact disjoint
    · simp only [remaining, aSame, bSame]

/-- When more rows arrive between tickets, the actual extracted step
still refines its own original pair obligation. -/
theorem step_after_append_spec (cursor : Cursor) (same openRows : Slice Usize)
    (initialSame initialOpen extraSame extraOpen : List Usize)
    (sameGrows : same.val = initialSame ++ extraSame)
    (openGrows : openRows.val = initialOpen ++ extraOpen)
    (safe : valid initialSame initialOpen cursor) :
    candidates.step cursor same openRows ⦃ out => StepAt initialSame initialOpen cursor out ⦄ := by
  obtain ⟨good, contents⟩ := append_frame initialSame initialOpen extraSame extraOpen cursor safe
  rw [← sameGrows, ← openGrows] at good contents
  step with step_spec cursor same openRows good as ⟨out, exactStep⟩
  cases out with
  | Invalid => exact exactStep
  | Finished =>
    change remaining initialSame initialOpen cursor = []
    rw [← contents]
    exact exactStep
  | Row index after =>
    obtain ⟨validAfter, bounds, emits⟩ := exactStep
    rw [sameGrows, openGrows] at validAfter
    obtain ⟨sourceAfter, exactRemaining⟩ :=
      restore_frame initialSame initialOpen extraSame extraOpen after
        (by rw [bounds]; exact capture_fits safe) validAfter
    rw [sameGrows, openGrows] at emits contents
    refine ⟨sourceAfter, bounds, ?_⟩
    rw [← contents, ← exactRemaining]
    exact emits

/-- The actual step consumes one unique pending opposite row, leaving
all other candidates and exactly their residual debt. -/
theorem step_partition_spec (cursor : Cursor) (same openRows : Slice Usize)
    (safe : valid same.val openRows.val cursor)
    (unique : (remaining same.val openRows.val cursor).Nodup) :
    candidates.step cursor same openRows ⦃ out =>
      match out with
      | .Invalid => False
      | .Finished => remaining same.val openRows.val cursor = []
      | .Row index after =>
          valid same.val openRows.val after ∧ captures after = captures cursor ∧
          (remaining same.val openRows.val after).Nodup ∧
          index.val ∉ remaining same.val openRows.val after ∧
          (remaining same.val openRows.val cursor).length =
            (remaining same.val openRows.val after).length + 1 ∧
          ∀ i, i ∈ remaining same.val openRows.val cursor ↔
            i = index.val ∨ i ∈ remaining same.val openRows.val after ⦄ := by
  step with step_spec cursor same openRows safe as ⟨out, exactStep⟩
  cases out with
  | Invalid => exact exactStep
  | Finished => exact exactStep
  | Row index after =>
    obtain ⟨good, bound, emits⟩ := exactStep
    have once := List.nodup_cons.mp (emits.nodup_iff.mp unique)
    refine ⟨good, bound, once.2, once.1, emits.length_eq, fun i => ?_⟩
    exact emits.mem_iff.trans List.mem_cons

/-- A transcript of serviced native join-cursor obligations. For a
growing map, each step is interpreted at its captured buckets. -/
inductive Served (same openRows : List Usize) : Cursor → List Nat → Prop where
  | finished {cursor : Cursor} : StepAt same openRows cursor .Finished →
      Served same openRows cursor []
  | next {cursor after : Cursor} {index : Usize} {tail : List Nat} :
      StepAt same openRows cursor (.Row index after) →
      Served same openRows after tail → Served same openRows cursor (index.val :: tail)

/-- A cursor that has drained emitted precisely its original obligation,
once per index when the initial index buckets form a partition. -/
theorem served_exact {same openRows : List Usize} {cursor : Cursor} {output : List Nat}
    (ran : Served same openRows cursor output) :
    (remaining same openRows cursor).Perm output := by
  induction ran with
  | finished closed =>
    rw [show remaining same openRows _ = [] from closed]
  | next consumed _ previous =>
    exact consumed.2.2.trans (previous.cons _)

end RwLogVerified.RuntimeJoinCursor
