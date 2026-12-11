import RwLogVerified.FailureReplay
import RwLogVerified.FailureReplaySource
import RwLogVerified.WordPlan

/-!
# Capturing a native atomic source join

The scanner reads only source expressions and atom handles. Successful
capture preserves source order, the private equality key, and the public
endpoint slots. A table is published only after reserving its full coverage.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog RwLog.Optimized

namespace RwLogVerified.FailureCapture

open WordPlan (Reads OnSuccess)
open FailureReplay (SlotsAt FactAt EntryAt SnapshotAt)
open Optimized.FailureReplay (Fact Candidate Entry Snapshot SourceBridge)
open Optimized.FiniteJoinPlan (readRows ground)
open FailureReplaySource (decodePair branch pin observe)

abbrev Pair := U32 × U32

variable {nm : Option Nat → Sym} {names : Nat → Name}

def atomName (nm : Option Nat → Sym) (code : U32) : Sym := nm (some code.val)

private theorem inspect_spec (arena : store.Store) (term : store.TermId) (hi : Inv arena)
    (hr : Room arena 1) : store.Store.inspect arena term ⦃ node next =>
      node = arena.nodes.val[term.val]? ∧ Reads arena next 1 ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · rename_i hb
    step with read_spec arena term hi (by scalar_tac) hr as ⟨node, next, hnode, hkeep⟩
    exact ⟨hnode.symm, ⟨hkeep.inv, hkeep.nodes, hkeep.tbl, hkeep.ticks.le⟩⟩
  · rw [WP.spec_ok]
    exact ⟨(List.getElem?_eq_none (by scalar_tac)).symm, Reads.refl arena hi 1⟩

private theorem atomic_span_spec (arena : store.Store) (raw : span.Span) (sp : Span)
    (h : SpanAt nm arena.nodes.val raw sp) (hi : Inv arena) (hr : Room arena 3) :
    failure_capture.atomic_span arena raw ⦃ result next =>
      Reads arena next 3 ∧ OnSuccess (fun pair =>
        readRows (.span sp) = some [decodePair (atomName nm) pair]) result ⦄ := by
  unfold failure_capture.atomic_span
  step with inspect_spec arena raw.c hi (hr.mono (by decide)) as ⟨head, after, hHead, hAfter⟩
  cases head with
  | none => exact (WP.spec_ok _).mpr ⟨hAfter.mono (by decide), trivial⟩
  | some head =>
    cases head
    all_goals try exact (WP.spec_ok _).mpr ⟨hAfter.mono (by decide), trivial⟩
    case Nil =>
      have hr2 : Room after 2 := hAfter.room hr
      step with inspect_spec after raw.l hAfter.inv (hr2.mono (by decide)) as ⟨left, afterL, hLeft, hAfterL⟩
      have hReadL := hAfter.trans hAfterL
      cases left with
      | none => exact (WP.spec_ok _).mpr ⟨hReadL.mono (by decide), trivial⟩
      | some left =>
        cases left
        all_goals try exact (WP.spec_ok _).mpr ⟨hReadL.mono (by decide), trivial⟩
        case Sym l =>
          have hr1 : Room afterL 1 := hReadL.room hr
          step with inspect_spec afterL raw.r hReadL.inv hr1 as ⟨right, afterR, hRight, hAfterR⟩
          cases right with
          | none => exact (WP.spec_ok _).mpr ⟨hReadL.trans hAfterR, trivial⟩
          | some right =>
            cases right
            all_goals try exact (WP.spec_ok _).mpr ⟨hReadL.trans hAfterR, trivial⟩
            case Sym r =>
              refine (WP.spec_ok _).mpr ⟨hReadL.trans hAfterR, ?_⟩
              have hc := encList_of_not_app h.c hHead.symm (by simp)
              have hl := h.l.of_sym ((hAfter.lookup _ _).mp hLeft.symm)
              have hrr := h.r.of_sym ((hReadL.lookup _ _).mp hRight.symm)
              simp [readRows, ground, hc, hl, hrr, decodePair, atomName, OnSuccess]

private structure FactorAt (nm : Option Nat → Sym) (q : Rel) (arena next : store.Store)
    (initial out : failure_capture.Rows) : Prop where
  fuel : out.remaining.val ≤ initial.remaining.val
  memory : out.pairs.val.length + out.remaining.val ≤ initial.pairs.val.length + initial.remaining.val
  reads : Reads arena next (3 * (initial.remaining.val - out.remaining.val))
  exact : out.declined = none → ∃ added, out.pairs.val = initial.pairs.val ++ added ∧
    readRows q = some (added.map (decodePair (atomName nm)))

private theorem read_factor_spec (arena : store.Store) (expr : eval.Expr) (q : Rel) (rows : failure_capture.Rows)
    (hi : Inv arena) (hq : ExprAt nm names arena expr q) (hr : Room arena (3 * rows.remaining.val))
    (hCapacity : rows.pairs.val.length + rows.remaining.val ≤ Usize.max) :
    failure_capture.read_factor arena expr rows ⦃ out next => FactorAt nm q arena next rows out ⦄ := by
  induction expr generalizing arena q rows <;> cases hq <;> unfold failure_capture.read_factor <;> split
  all_goals try solve
    | exact (WP.spec_ok _).mpr ⟨le_rfl, le_rfl, Reads.refl _ hi _, by simp⟩
  case Seq.seq.isFalse | And.and.isFalse | Conv.conv.isFalse | Call.call.isFalse =>
    rename_i hFuel
    step with Usize.sub_spec (x := rows.remaining) (y := 1#usize) (by scalar_tac) as ⟨remaining, hRemaining, _⟩
    exact ⟨by scalar_tac, by scalar_tac, Reads.refl _ hi _, fun hfalse => by cases hfalse⟩
  case Zero.zero.isFalse =>
    rename_i hFuel
    step with Usize.sub_spec (x := rows.remaining) (y := 1#usize) (by scalar_tac) as ⟨remaining, hRemaining, _⟩
    exact ⟨by scalar_tac, by scalar_tac, Reads.refl _ hi _, fun _ => ⟨[], by simp, rfl⟩⟩
  case Span.span.isFalse =>
    rename_i raw source hSpan hFuel
    step with Usize.sub_spec (x := rows.remaining) (y := 1#usize) (by scalar_tac) as ⟨remaining, hRemaining, _⟩
    have hSpent : rows.remaining.val = remaining.val + 1 := by scalar_tac
    have hRoom : Room arena 3 := hr.mono (by omega)
    step with atomic_span_spec arena raw source hSpan hi hRoom as ⟨atom, after, hRead, hAtom⟩
    have hz : rows.remaining.val - remaining.val = 1 := by omega
    have hFuelLeft : remaining.val ≤ rows.remaining.val := by omega
    have hMemory : rows.pairs.val.length + remaining.val ≤ rows.pairs.val.length + rows.remaining.val := by omega
    cases atom with
    | none => exact (WP.spec_ok _).mpr ⟨hFuelLeft, hMemory, by simpa [hz] using hRead, fun hn => by cases hn⟩
    | some pair =>
      step with Vec.push_spec rows.pairs pair (by omega) as ⟨out, hOut⟩
      refine ⟨hFuelLeft, ?_, by simpa [hz] using hRead, fun _ => ⟨[pair], hOut, hAtom⟩⟩
      simp [hOut]
      omega
  case Or.or.isFalse =>
    rename_i left right ihL ihR l r hL hR hFuel
    step with Usize.sub_spec (x := rows.remaining) (y := 1#usize) (by scalar_tac) as ⟨remaining, hRemaining, _⟩
    have hSpent : rows.remaining.val = remaining.val + 1 := by scalar_tac
    have hRoomL : Room arena (3 * remaining.val) := hr.mono (by omega)
    have hCapacityL : ({ rows with remaining }).pairs.val.length + remaining.val ≤ Usize.max := by
      dsimp
      omega
    step with ihL arena l { rows with remaining } hi hL hRoomL hCapacityL as ⟨out, after, hOut⟩
    have hFuelL := hOut.fuel
    have hMemL := hOut.memory
    have hReadL := hOut.reads
    dsimp only at hFuelL hMemL hReadL
    change (if core.option.Option.is_some out.declined = true then ok (out, after)
      else failure_capture.read_factor after right out) ⦃ result next => FactorAt nm (.or l r) arena next rows result ⦄
    by_cases hDeclined : core.option.Option.is_some out.declined = true
    · rw [ite_eq_left hDeclined]
      refine (WP.spec_ok _).mpr ⟨by omega, by omega, hReadL.mono (by omega), ?_⟩
      intro hNone
      rw [hNone] at hDeclined
      cases hDeclined
    · rw [ite_eq_right hDeclined]
      have hDecline : out.declined = none := by
        cases h : out.declined with
        | none => rfl
        | some d =>
          have hSome : core.option.Option.is_some (some d) = true := rfl
          exact (hDeclined (by simpa only [h] using hSome)).elim
      have hRoom : Room after (3 * out.remaining.val) := by
        have hc := hReadL.ticks
        unfold Room at hr ⊢
        omega
      have hR' := hR.extends hReadL.extends
      refine WP.spec_mono (ihR after r out hReadL.inv hR' hRoom (by omega)) ?_
      rintro ⟨nextRows, nextArena⟩ hh
      have hFuelR := hh.fuel
      have hMemR := hh.memory
      refine ⟨by omega, by omega, (hReadL.trans hh.reads).mono (by omega), ?_⟩
      intro hSuccess
      obtain ⟨leftPairs, heL, hLeft⟩ := hOut.exact hDecline
      obtain ⟨rightPairs, heR, hRight⟩ := hh.exact hSuccess
      exact ⟨leftPairs ++ rightPairs, by simp [heR, heL, List.append_assoc], by simp [readRows, hLeft, hRight]⟩

private def leftModel (row : Pair) : Fact 2 1 U32 := ⟨pin 0 row.1, fun _ => row.2, 1⟩
private def rightModel (row : Pair) : Fact 2 1 U32 := ⟨pin 1 row.2, fun _ => row.1, 1⟩

private def entryModel (left right : Pair) : Entry 2 U32 :=
  .candidate ⟨1, 0, leftModel left, rightModel right⟩

private def cross (left right : List Pair) : List (Entry 2 U32) :=
  left.flatMap fun l => right.map (entryModel l)

private theorem cross_length (left right : List Pair) : (cross left right).length = left.length * right.length := by
  induction left with
  | nil => simp [cross]
  | cons l tail ih =>
    simp only [cross, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul, Nat.one_mul]
    omega

private theorem compiled_entries (id : Nat) (left right : List Pair) :
    (Snapshot.compile id [branch left right]).entries = .alternative :: cross left right := by
  simp only [Snapshot.compile, branch, Optimized.FailureReplay.Alternative.entries, cross,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, List.map_map, Function.comp_def]
  rfl

private theorem new_vec_room (α : Type) : (Vec.new α).val.length < Usize.max := by
  have := usize_max_ge
  simp [Vec.new]
  omega

private theorem left_fact_spec (pair : Pair) :
    failure_capture.left_fact pair ⦃ raw => FactAt raw (leftModel pair) ⦄ := by
  rcases pair with ⟨x, key⟩
  unfold failure_capture.left_fact
  step with Vec.push_spec (Vec.new (Option U32)) (some x) (new_vec_room _) as ⟨first, hf⟩
  step with Vec.push_spec first none (by have := usize_max_ge; simp [hf, Vec.new]; omega) as ⟨bindings, hb⟩
  step with Vec.push_spec (Vec.new U32) key (new_vec_room _) as ⟨keys, hk⟩
  refine ⟨⟨by simp [Vec.deref, hb, hf], ?_⟩, ⟨by simp [Vec.deref, hk], ?_⟩, rfl⟩
  · intro i
    fin_cases i <;> simp [Vec.deref, hb, hf, leftModel, pin]
  · intro i
    fin_cases i
    simp [Vec.deref, hk, leftModel]

private theorem right_fact_spec (pair : Pair) :
    failure_capture.right_fact pair ⦃ raw => FactAt raw (rightModel pair) ⦄ := by
  rcases pair with ⟨key, y⟩
  unfold failure_capture.right_fact
  step with Vec.push_spec (Vec.new (Option U32)) none (new_vec_room _) as ⟨first, hf⟩
  step with Vec.push_spec first (some y) (by have := usize_max_ge; simp [hf, Vec.new]; omega) as ⟨bindings, hb⟩
  step with Vec.push_spec (Vec.new U32) key (new_vec_room _) as ⟨keys, hk⟩
  refine ⟨⟨by simp [Vec.deref, hb, hf], ?_⟩, ⟨by simp [Vec.deref, hk], ?_⟩, rfl⟩
  · intro i
    fin_cases i <;> simp [Vec.deref, hb, hf, rightModel, pin]
  · intro i
    fin_cases i
    simp [Vec.deref, hk, rightModel]

private theorem append_right_loop_spec (initial : Vec failure_replay.Entry) (earlier : List (Entry 2 U32))
    (left : Pair) (right : Slice Pair) (index : Usize) (hi : index.val ≤ right.val.length)
    (hInitial : List.Forall₂ EntryAt initial.val (earlier ++ (right.val.take index.val).map (entryModel left)))
    (hRoom : earlier.length + right.val.length ≤ Usize.max) :
    failure_capture.append_right_loop initial left right index ⦃ out =>
      List.Forall₂ EntryAt out.val (earlier ++ right.val.map (entryModel left)) ⦄ := by
  unfold failure_capture.append_right_loop
  apply loop.spec_decr_nat (fun (st : Vec failure_replay.Entry × Usize) => right.val.length - st.2.val)
    (fun st => st.2.val ≤ right.val.length ∧
      List.Forall₂ EntryAt st.1.val (earlier ++ (right.val.take st.2.val).map (entryModel left)))
  · rintro ⟨entries, j⟩ ⟨hbound, hEntries⟩
    unfold failure_capture.append_right_loop.body
    dsimp only at hbound hEntries ⊢
    split
    · rename_i hj
      have hj' : j.val < right.val.length := by scalar_tac
      have hLen : entries.val.length = earlier.length + j.val := by
        simpa [List.length_take, Nat.min_eq_left hbound] using hEntries.length_eq
      step with left_fact_spec left as ⟨l, hl⟩
      step with Slice.index_usize_spec right j hj' as ⟨pair, hPair⟩
      step with right_fact_spec pair as ⟨r, hr⟩
      let candidate : failure_replay.Entry := .Candidate ⟨l, r, 0#usize⟩
      step with Vec.push_spec entries candidate (by omega) as ⟨next, hNext⟩
      step with Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac) as ⟨j', hjNew⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hNext, hjNew, List.take_succ_eq_append_getElem hj', List.map_append, List.map_singleton, ← List.append_assoc]
      apply List.rel_append hEntries
      exact .cons (.candidate ⟨hl, hPair ▸ hr, rfl⟩) .nil
    · rename_i hLimit
      rw [WP.spec_ok]
      have he : right.val.length ≤ j.val := by scalar_tac
      simpa only [List.take_of_length_le he] using hEntries
  · exact ⟨hi, hInitial⟩

private theorem append_right_spec (initial : Vec failure_replay.Entry) (earlier : List (Entry 2 U32))
    (left : Pair) (right : Slice Pair) (h : List.Forall₂ EntryAt initial.val earlier)
    (hRoom : earlier.length + right.val.length ≤ Usize.max) :
    failure_capture.append_right initial left right ⦃ out =>
      List.Forall₂ EntryAt out.val (earlier ++ right.val.map (entryModel left)) ⦄ := by
  apply append_right_loop_spec initial earlier left right 0#usize (Nat.zero_le _) _ hRoom
  simpa using h

private theorem materialize_loop_spec (left right : Slice Pair) (initial : Vec failure_replay.Entry)
    (index : Usize) (hi : index.val ≤ left.val.length)
    (hInitial : List.Forall₂ EntryAt initial.val (.alternative :: cross (left.val.take index.val) right.val))
    (hRoom : 1 + left.val.length * right.val.length ≤ Usize.max) :
    failure_capture.materialize_loop left right initial index ⦃ out =>
      List.Forall₂ EntryAt out.val (.alternative :: cross left.val right.val) ⦄ := by
  unfold failure_capture.materialize_loop
  apply loop.spec_decr_nat (fun (st : Vec failure_replay.Entry × Usize) => left.val.length - st.2.val)
    (fun st => st.2.val ≤ left.val.length ∧
      List.Forall₂ EntryAt st.1.val (.alternative :: cross (left.val.take st.2.val) right.val))
  · rintro ⟨entries, i⟩ ⟨hi, hEntries⟩
    unfold failure_capture.materialize_loop.body
    dsimp only at hi hEntries ⊢
    split
    · rename_i hIndex
      have hIdx : i.val < left.val.length := by scalar_tac
      have hBound : 1 + (i.val + 1) * right.val.length ≤ Usize.max :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right right.val.length (by omega : i.val + 1 ≤ left.val.length)) 1).trans hRoom
      have hCap : (.alternative :: cross (left.val.take i.val) right.val).length + right.val.length ≤ Usize.max := by
        simp only [List.length_cons, cross_length, List.length_take, Nat.min_eq_left hi]
        rw [Nat.add_mul] at hBound
        omega
      step with Slice.index_usize_spec left i hIdx as ⟨pair, hPair⟩
      step with append_right_spec entries _ pair right hEntries hCap as ⟨updated, hUpdated⟩
      step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hNext, List.take_succ_eq_append_getElem hIdx]
      simpa only [cross, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, hPair] using hUpdated
    · rename_i hLimit
      rw [WP.spec_ok]
      have he : left.val.length ≤ i.val := by scalar_tac
      simpa only [List.take_of_length_le he] using hEntries
  · exact ⟨hi, hInitial⟩

private theorem materialize_spec (left right : Slice Pair) (hRoom : 1 + left.val.length * right.val.length ≤ Usize.max) :
    failure_capture.materialize left right ⦃ table =>
      List.Forall₂ EntryAt table.entries.val (.alternative :: cross left.val right.val) ⦄ := by
  unfold failure_capture.materialize
  step with Vec.push_spec (Vec.new failure_replay.Entry) .Alternative (new_vec_room _) as ⟨start, hs⟩
  have hstart : List.Forall₂ EntryAt start.val (.alternative :: cross (left.val.take 0) right.val) := by
    simp [hs, cross]
    exact EntryAt.alternative
  step with materialize_loop_spec left right start 0#usize (Nat.zero_le _) hstart hRoom as ⟨out, hOut⟩
  exact hOut

private theorem fits_spec (left right limit : Usize) : failure_capture.fits left right limit ⦃ result =>
    result = true ↔ 1 + left.val * right.val ≤ limit.val ⦄ := by
  unfold failure_capture.fits
  split
  · rename_i hz
    rw [WP.spec_ok]
    have hzero : limit.val = 0 := by scalar_tac
    simp [hzero]
  · rename_i hn
    split
    · rename_i hleft
      rw [WP.spec_ok]
      have hz : left.val = 0 := by scalar_tac
      simp only [hz, Nat.zero_mul, Nat.add_zero, true_iff]
      scalar_tac
    · rename_i hleft
      step with Usize.sub_spec (x := limit) (y := 1#usize) (by scalar_tac) as ⟨free, hfree, _⟩
      step with Usize.div_spec free (y := left) (by scalar_tac) as ⟨quo, hquo⟩
      simp only [decide_eq_true_eq]
      have hl : 0 < left.val := by scalar_tac
      have hquot : quo.val = (limit.val - 1) / left.val := by rw [hquo, hfree]
      change right.val ≤ quo.val ↔ _
      rw [hquot, Nat.le_div_iff_mul_le hl, Nat.mul_comm right.val left.val]
      omega

private theorem maximum_spec : failure_capture.MAX_ENTRIES ⦃ fun _ => True ⦄ := by
  unfold failure_capture.MAX_ENTRIES
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signed, _⟩
  step with Usize.div_spec signed (y := 256#usize) (by simp) as ⟨limit, _⟩

def view (table : failure_capture.Captured) : failure_replay.Snapshot := ⟨2#usize, table.entries.deref⟩

theorem snapshot_spec (table : failure_capture.Captured) :
    failure_capture.Captured.snapshot table ⦃ result => result = view table ⦄ := by
  simp [failure_capture.Captured.snapshot, failure_replay.snapshot, view]

def CapturedAt (encode : Sym → Option U32) (query : Rel) (table : failure_capture.Captured) : Prop :=
  ∃ model : Snapshot 2 U32, FailureReplaySource.compile encode 0 query = some model ∧ SnapshotAt (view table) model

structure CaptureAt (encode : Sym → Option U32) (q : Rel) (fuel : Usize) (arena next : store.Store)
    (result : failure_capture.CaptureReport) : Prop where
  budget : result.charged.val ≤ fuel.val
  reads : Reads arena next (3 * result.charged.val)
  status : match result.status with
    | .Ready table => CapturedAt encode q table
    | .Declined _ => True

private theorem read_done_source (nm : Option Nat → Sym) (q : Rel) (arena next : store.Store)
    (initial out : failure_capture.Rows) (h : FactorAt nm q arena next initial out)
    (hempty : initial.pairs.val = []) (hReady : out.declined = none) :
    readRows q = some (out.pairs.val.map (decodePair (atomName nm))) := by
  obtain ⟨added, he, hr⟩ := h.exact hReady
  simpa [he, hempty] using hr

/-- Checked capture retains the arena, bounds the optional work and emits
only a full table for the recognized source composition. -/
theorem capture_spec (arena : store.Store) (query : eval.Expr) (q : Rel) (hi : Inv arena)
    (hq : ExprAt nm names arena query q) (encode : Sym → Option U32)
    (hcode : ∀ key, encode (atomName nm key) = some key) (fuel capacity : Usize)
    (hr : Room arena (3 * fuel.val)) :
    failure_capture.capture arena query fuel capacity ⦃ result next => CaptureAt encode q fuel arena next result ⦄ := by
  cases hq <;> unfold failure_capture.capture <;> split
  all_goals try solve
    | exact (WP.spec_ok _).mpr ⟨Nat.zero_le _, Reads.refl _ hi _, trivial⟩
    | exact (WP.spec_ok _).mpr ⟨by scalar_tac, Reads.refl _ hi _, trivial⟩
  case seq.isFalse =>
    rename_i left right l r hL hR hfuel
    step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨remaining, hRem, _⟩
    let start : failure_capture.Rows := ⟨Vec.new Pair, remaining, none⟩
    step with read_factor_spec arena left l start hi hL (hr.mono (by dsimp [start]; scalar_tac))
      (by simp [start]; scalar_tac) as ⟨first, arena1, hFirst⟩
    have hRead := hFirst.reads
    have hf := hFirst.fuel
    dsimp only [start] at hRead hf
    cases hDecl : first.declined with
    | some d =>
      step with Usize.sub_spec (x := fuel) (y := first.remaining) (by scalar_tac) as ⟨charged, hc, _⟩
      exact ⟨by scalar_tac, hRead.mono (by scalar_tac), trivial⟩
    | none =>
      have hroom : Room arena1 (3 * first.remaining.val) := by
        have hTick := hRead.ticks
        unfold Room at hr ⊢
        omega
      let startRight : failure_capture.Rows := ⟨Vec.new Pair, first.remaining, none⟩
      step with read_factor_spec arena1 right r startRight hRead.inv (hR.extends hRead.extends)
        hroom (by simp [startRight]; scalar_tac) as ⟨second, arena2, hSecond⟩
      have hReadR := hSecond.reads
      have hFuelR := hSecond.fuel
      dsimp only [startRight] at hReadR hFuelR
      step with Usize.sub_spec (x := fuel) (y := second.remaining) (by scalar_tac) as ⟨charged, hCharged, _⟩
      have hReads : Reads arena arena2 (3 * charged.val) := (hRead.trans hReadR).mono (by omega)
      have hUsed : charged.val ≤ fuel.val := by scalar_tac
      cases hDeclR : second.declined with
      | some d => exact (WP.spec_ok _).mpr ⟨hUsed, hReads, trivial⟩
      | none =>
        step with fits_spec first.pairs.len second.pairs.len capacity as ⟨firstFits, hFirstFits⟩
        split
        · step with maximum_spec as ⟨max⟩
          step with fits_spec first.pairs.len second.pairs.len max as ⟨maxFits, hMaxFits⟩
          split
          · step with fits_spec first.pairs.len second.pairs.len second.remaining as ⟨fitsFuel, hFitsFuel⟩
            split
            · rename_i enoughFuel
              have hEntryBound : 1 + first.pairs.val.length * second.pairs.val.length ≤ second.remaining.val := by
                have hf := hFitsFuel.mp enoughFuel
                scalar_tac
              have hBound : 1 + first.pairs.deref.val.length * second.pairs.deref.val.length ≤ Usize.max := by
                have hMax : second.remaining.val ≤ Usize.max := by scalar_tac
                simpa [Vec.deref] using hEntryBound.trans hMax
              step with materialize_spec first.pairs.deref second.pairs.deref hBound as ⟨table, hTable⟩
              have hTableLen : table.entries.val.length = 1 + first.pairs.val.length * second.pairs.val.length := by
                simpa [cross_length, Vec.deref, Nat.add_comm] using hTable.length_eq
              step with Usize.add_spec (x := charged) (y := table.entries.len) (by scalar_tac) as ⟨total, hTotal⟩
              have hl := read_done_source nm l arena arena1 start first hFirst (by rfl) hDecl
              have hrr := read_done_source nm r arena1 arena2 startRight second hSecond (by rfl) hDeclR
              refine ⟨by scalar_tac, hReads.mono (by dsimp; omega), _,
                FailureReplaySource.compile_single_join hcode 0 _ _ hl hrr, rfl, ?_⟩
              rw [compiled_entries]
              simpa [view, Vec.deref] using hTable
            · exact (WP.spec_ok _).mpr ⟨hUsed, hReads, trivial⟩
          · exact (WP.spec_ok _).mpr ⟨hUsed, hReads, trivial⟩
        · exact (WP.spec_ok _).mpr ⟨hUsed, hReads, trivial⟩

/-- A table obtained directly from source has the same bounded coverage as
its Lean compilation. The arena representation supplies the atomic labels. -/
theorem captured_sourceBridge {encode : Sym → Option U32} {q : Rel} {table : failure_capture.Captured}
    (h : CapturedAt encode q table) (P : Program) (hinj : Function.Injective nm)
    (hkeys : ∀ sym key, encode sym = some key → atomName nm key = sym) :
    ∃ model : Snapshot 2 U32, SnapshotAt (view table) model ∧ SourceBridge model P q (observe (atomName nm)) := by
  obtain ⟨snapshot, hcompile, htable⟩ := h
  have hAtom : Function.Injective (atomName nm) := by
    intro a b he
    have hv := Option.some.inj (hinj he)
    scalar_tac
  exact ⟨snapshot, htable, FailureReplaySource.compile_sourceBridge hkeys hAtom P q 0 hcompile⟩

end RwLogVerified.FailureCapture
