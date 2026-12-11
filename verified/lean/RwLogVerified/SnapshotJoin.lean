import RwLogVerified.ProducerStreamsInit
import RwLog.Optimized.SnapshotJoin

/-!
# Native producer-range equijoins

The read accessors expose one immutable catalog entry at an absolute
producer position. The join keeps independent cursors and returns one
ordered pair of fact IDs at a time.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.SnapshotJoin

open RwLogVerified.ProducerStreams
open producer_streams (Entry Store Stream)
open snapshot_join (Active Candidate Prefix Step)
abbrev Join := snapshot_join.SnapshotJoin

def readAt (store : Store) (producer : Usize) (pos : Nat) : Option Entry := do
  let stream ← store.streams.val[producer.val]?
  (history store.catalog.val stream)[pos]?

theorem snapshot_len_spec (store : Store) (producer : Usize) (h : StoreOK store) :
    store.snapshot_len producer ⦃ result =>
      result.map (fun len => len.val) = (store.streams.val[producer.val]?).map frontier ⦄ := by
  unfold producer_streams.Store.snapshot_len
  dsimp only
  split
  · rename_i hbad
    have hp : store.streams.val.length ≤ producer.val := by scalar_tac
    simp [WP.spec_ok, List.getElem?_eq_none hp]
  · rename_i hgood
    have hp : producer.val < store.streams.val.length := by scalar_tac
    step with Vec.index_usize_spec store.streams producer hp as ⟨stream, hs⟩
    have hroom : frontier stream ≤ Usize.max := hs.symm ▸ (h.streams _ hp).bounded
    step with Usize.add_spec (x := stream.retained.len) (y := stream.live.len)
      (by simpa [frontier] using hroom) as ⟨len, hlen⟩
    simp [List.getElem?_eq_getElem hp, ← hs, hlen, frontier]

theorem snapshot_entry_spec (store : Store) (producer pos : Usize) (h : StoreOK store) :
    store.snapshot_entry producer pos ⦃ result => result = readAt store producer pos.val ⦄ := by
  unfold producer_streams.Store.snapshot_entry
  dsimp only
  split
  · rename_i hbad
    have hp : store.streams.val.length ≤ producer.val := by scalar_tac
    simp [WP.spec_ok, readAt, List.getElem?_eq_none hp]
  · rename_i hgood
    have hp : producer.val < store.streams.val.length := by scalar_tac
    step with Vec.index_usize_spec store.streams producer hp as ⟨stream, hs⟩
    have hinv : StreamOK store.catalog.val stream := hs.symm ▸ h.streams _ hp
    have hread : readAt store producer pos.val = (history store.catalog.val stream)[pos.val]? := by
      simp [readAt, List.getElem?_eq_getElem hp, ← hs]
    split
    · rename_i hleft
      have hi : pos.val < stream.retained.val.length := by scalar_tac
      step with Vec.index_usize_spec stream.retained pos hi as ⟨id, hid⟩
      have hidMem := hinv.retained id (hid ▸ List.getElem_mem hi)
      step with Vec.index_usize_spec store.catalog id hidMem as ⟨payload, hpayload⟩
      rw [hread]
      unfold history
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
        List.getElem?_eq_getElem hi, ← hid]
      simp [resolve, List.getElem?_eq_getElem hidMem, hpayload]
    · rename_i hright
      have hc : stream.retained.val.length ≤ pos.val := by scalar_tac
      step with Usize.sub_spec (x := pos) (y := stream.retained.len)
        (by simpa using hc) as ⟨offset, hoff, _⟩
      have he : offset.val = pos.val - stream.retained.val.length := by
        simpa using hoff
      have hread' : readAt store producer pos.val = stream.live.val[offset.val]? := by
        rw [hread, history, List.getElem?_append_right (by simpa using hc), List.length_map, ← he]
      split
      · rename_i hlt
        have hi : offset.val < stream.live.val.length := by scalar_tac
        step with Vec.index_usize_spec stream.live offset hi as ⟨entry, hentry⟩
        simp [hread', List.getElem?_eq_getElem hi, hentry]
      · rename_i hge
        have hi : stream.live.val.length ≤ offset.val := by scalar_tac
        simp [WP.spec_ok, hread', List.getElem?_eq_none hi]

def View (store : Store) (range : Prefix) (entries : List Entry) : Prop :=
  ∃ stream, store.streams.val[range.producer.val]? = some stream ∧
    range.limit.val ≤ frontier stream ∧ entries = (history store.catalog.val stream).take range.limit.val

theorem View.length {store : Store} {range : Prefix} {entries : List Entry}
    (h : View store range entries) : entries.length = range.limit.val := by
  obtain ⟨stream, _, hb, rfl⟩ := h
  simp [Nat.min_eq_left hb]

theorem View.read_eq {store : Store} {range : Prefix} {entries : List Entry}
    (h : View store range entries) (pos : Nat) (hp : pos < range.limit.val) :
    readAt store range.producer pos = entries[pos]? := by
  obtain ⟨stream, hs, _, rfl⟩ := h
  simp [readAt, hs, List.getElem?_take_of_lt hp]

private theorem capture_spec (req : Prefix) (front : Usize) :
    snapshot_join.capture req front ⦃ result =>
      result.producer = req.producer ∧ result.limit.val = min req.limit.val front.val ⦄ := by
  unfold snapshot_join.capture
  split
  · rename_i h
    rw [WP.spec_ok, Nat.min_eq_left (by scalar_tac)]
    exact ⟨rfl, rfl⟩
  · rename_i h
    rw [WP.spec_ok, Nat.min_eq_right (by scalar_tac)]
    exact ⟨rfl, rfl⟩

private theorem empty_buckets_spec (cap : Usize) :
    snapshot_join.empty_buckets cap ⦃ buckets =>
      buckets.val = List.replicate cap.val (Vec.new Usize) ⦄ := by
  unfold snapshot_join.empty_buckets snapshot_join.empty_buckets_loop
  apply loop.spec_decr_nat (fun buckets : Vec (Vec Usize) => cap.val - buckets.val.length)
    (fun buckets => buckets.val.length ≤ cap.val ∧
      buckets.val = List.replicate buckets.val.length (Vec.new Usize))
  · intro buckets ⟨hlen, hrows⟩
    unfold snapshot_join.empty_buckets_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : buckets.val.length < cap.val := by
        have hi' : buckets.len.val < cap.val := hlt
        rwa [Vec.len_val] at hi'
      have hu := cap.hrBounds
      rw [UScalar.rMax_eq_max, UScalar.max_USize_eq] at hu
      have hroom : buckets.val.length < Usize.max := by omega
      step with Vec.push_spec buckets (Vec.new Usize) hroom as ⟨out, hout⟩
      have he : out.val.length = buckets.val.length + 1 := by simp [hout]
      refine ⟨by omega, ?_, by omega⟩
      rw [he, List.replicate_succ', ← hrows, hout]
    · rename_i hge
      have ho : cap.val ≤ buckets.val.length := by
        have he' : ¬ buckets.len.val < cap.val := hge
        rw [Vec.len_val] at he'
        change ¬ buckets.val.length < cap.val at he'
        omega
      have he : buckets.val.length = cap.val := by omega
      rw [WP.spec_ok]
      simpa only [he] using hrows
  · simp

theorem start_spec (store : Store) (left right : Prefix) (capacity : Usize) (h : StoreOK store) :
    snapshot_join.SnapshotJoin.start store left right capacity ⦃ result =>
      match result with
      | .CapacityLimit original => original = store ∧ maxSlots < capacity.val
      | .InvalidProducer original => original = store ∧
          (store.streams.val.length ≤ left.producer.val ∨ store.streams.val.length ≤ right.producer.val)
      | .Ready join =>
          join.store = store ∧ join.left.producer = left.producer ∧ join.right.producer = right.producer ∧
          (∃ l r, View store join.left l ∧ View store join.right r ∧
            join.left.limit.val = min left.limit.val
              (((store.streams.val[left.producer.val]?).map frontier).getD 0) ∧
            join.right.limit.val = min right.limit.val
              (((store.streams.val[right.producer.val]?).map frontier).getD 0)) ∧
          join.left_pos = 0#usize ∧ join.right_pos = 0#usize ∧ join.active = none ∧
          join.buckets.val = List.replicate capacity.val (Vec.new Usize) ⦄ := by
  unfold snapshot_join.SnapshotJoin.start
  step with max_slots_spec as ⟨limit, hlimit⟩
  split
  · rename_i hbad
    rw [WP.spec_ok]
    exact ⟨rfl, by scalar_tac⟩
  · step with snapshot_len_spec store left.producer h as ⟨leftLen, hleft⟩
    cases hl : store.streams.val[left.producer.val]? with
    | none =>
      have he : leftLen = none := by cases leftLen <;> simp_all
      simp only [he, WP.spec_ok]
      exact ⟨trivial, Or.inl (List.getElem?_eq_none_iff.mp hl)⟩
    | some l =>
      cases leftLen with
      | none => simp [hl] at hleft
      | some lf =>
        have hlf : lf.val = frontier l := by simpa [hl] using hleft
        step with snapshot_len_spec store right.producer h as ⟨rightLen, hright⟩
        cases hr : store.streams.val[right.producer.val]? with
        | none =>
          have he : rightLen = none := by cases rightLen <;> simp_all
          simp only [he, WP.spec_ok]
          exact ⟨trivial, Or.inr (List.getElem?_eq_none_iff.mp hr)⟩
        | some r =>
          cases rightLen with
          | none => simp [hr] at hright
          | some rf =>
            have hrf : rf.val = frontier r := by simpa [hr] using hright
            step with capture_spec left lf as ⟨lcap, hlp, hll⟩
            step with capture_spec right rf as ⟨rcap, hrp, hrl⟩
            step with empty_buckets_spec capacity as ⟨buckets, hb⟩
            refine ⟨hlp, hrp, ⟨(history store.catalog.val l).take lcap.limit.val,
              (history store.catalog.val r).take rcap.limit.val, ?_, ?_, ?_, ?_⟩, hb⟩
            · exact ⟨l, by rwa [hlp], by rw [hll, hlf]; exact Nat.min_le_right _ _, rfl⟩
            · exact ⟨r, by rwa [hrp], by rw [hrl, hrf]; exact Nat.min_le_right _ _, rfl⟩
            · simpa [hl, hlf] using hll
            · simpa [hr, hrf] using hrl

def rowIds (entries : List Entry) (key : Nat) : List Usize :=
  (entries.filter (fun entry => entry.payload.val == key)).map Entry.id

def pairsFor (left : Entry) (right : List Entry) : List Candidate :=
  (rowIds right left.payload.val).reverse.map (fun id => ⟨left.id, id⟩)

def expected (left right : List Entry) : List Candidate :=
  left.flatMap fun entry => pairsFor entry right

theorem mem_expected_iff (left right : List Entry) (pair : Candidate) :
    pair ∈ expected left right ↔
      ∃ l ∈ left, ∃ r ∈ right, r.payload = l.payload ∧ (⟨l.id, r.id⟩ : Candidate) = pair := by
  simp only [expected, pairsFor, rowIds, List.mem_flatMap, List.mem_map, List.mem_reverse,
    List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨l, hl, id, ⟨r, ⟨hr, hk⟩, rfl⟩, hp⟩
    exact ⟨l, hl, r, hr, UScalar.eq_of_val_eq hk, hp⟩
  · rintro ⟨l, hl, r, hr, hk, hp⟩
    exact ⟨l, hl, r.id, ⟨r, ⟨hr, congrArg (fun n => n.val) hk⟩, rfl⟩, hp⟩

def ActiveAt (buckets : Vec (Vec Usize)) : Option Active → Prop
  | none => True
  | some a => ∃ row, buckets.val[a.key.val]? = some row ∧
      0 < a.remaining.val ∧ a.remaining.val ≤ row.val.length

def pending (buckets : Vec (Vec Usize)) : Option Active → List Candidate
  | none => []
  | some a =>
    match buckets.val[a.key.val]? with
    | none => []
    | some row =>
      (row.val.take a.remaining.val).reverse.map (fun id => ⟨a.left, id⟩)

def future (state : Join) (left right : List Entry) : List Candidate :=
  pending state.buckets state.active ++ expected (left.drop state.left_pos.val) right

def todo (state : Join) (left right : List Entry) : Nat :=
  (right.length - state.right_pos.val) + (left.length - state.left_pos.val) +
    (future state left right).length

structure CursorAt (state : Join) (left right : List Entry) (emitted : List Candidate) : Prop where
  store : StoreOK state.store
  leftView : View state.store state.left left
  rightView : View state.store state.right right
  leftBound : state.left_pos.val ≤ left.length
  rightBound : state.right_pos.val ≤ right.length
  rows : ∀ i (hi : i < state.buckets.val.length),
    (state.buckets.val[i]).val = rowIds (right.take state.right_pos.val) i
  indexedKeys : ∀ e ∈ right.take state.right_pos.val, e.payload.val < state.buckets.val.length
  phase : state.right_pos.val < right.length → state.active = none
  active : ActiveAt state.buckets state.active
  ledger : emitted ++ future state left right = expected left right

theorem CursorAt.prefix {state : Join} {left right : List Entry} {emitted : List Candidate}
    (h : CursorAt state left right emitted) : emitted <+: expected left right :=
  ⟨future state left right, h.ledger⟩

theorem CursorAt.sound {state : Join} {left right : List Entry} {emitted : List Candidate}
    (h : CursorAt state left right emitted) {pair : Candidate} (hp : pair ∈ emitted) :
    ∃ l ∈ left, ∃ r ∈ right, r.payload = l.payload ∧ (⟨l.id, r.id⟩ : Candidate) = pair :=
  (mem_expected_iff left right pair).mp (h.prefix.subset hp)

theorem start_cursor (store : Store) (left right : Prefix) (capacity : Usize)
    (h : StoreOK store) :
    snapshot_join.SnapshotJoin.start store left right capacity ⦃ result =>
      match result with
      | .Ready state => ∃ l r, CursorAt state l r []
      | .InvalidProducer original | .CapacityLimit original => original = store ⦄ := by
  step with start_spec store left right capacity h as ⟨result, hs⟩
  cases result with
  | InvalidProducer original => exact hs.1
  | CapacityLimit original => exact hs.1
  | Ready state =>
    obtain ⟨he, _, _, ⟨l, r, hl, hr, _, _⟩, hp, hq, ha, hb⟩ := hs
    refine ⟨l, r, he.symm ▸ h, he.symm ▸ hl, he.symm ▸ hr, ?_, ?_, ?_, ?_, fun _ => ha, ?_, ?_⟩
    · simp [hp]
    · simp [hq]
    · intro i hi
      simp [hb, rowIds, hq]
    · simp [hq]
    · simp [ha, ActiveAt]
    · simp [future, hp, ha, pending]

private theorem u32_fits_usize (payload : U32) : payload.val ≤ UScalar.max .Usize := by
  have hb := payload.hrBounds
  rw [UScalar.rMax_eq_max] at hb
  refine hb.trans ?_
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq,
      UScalar.max, U32.max_eq, h]

private theorem rowIds_length_le (right : List Entry) (key : Nat) :
    (rowIds right key).length ≤ right.length := by
  simp [rowIds, List.length_filter_le]

private theorem rowIds_empty {right : List Entry} {keys key : Nat}
    (h : ∀ e ∈ right, e.payload.val < keys) (hk : keys ≤ key) :
    rowIds right key = [] := by
  unfold rowIds
  have hf : right.filter (fun entry => entry.payload.val == key) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he heq
    have hk := beq_iff_eq.mp heq
    have hb := h e he
    omega
  simp [hf]

private theorem active_for_left (buckets : Vec (Vec Usize)) (rawKey : Usize) (entry : Entry)
    (right : List Entry) (hk : rawKey.val = entry.payload.val)
    (rows : ∀ i (hi : i < buckets.val.length), buckets.val[i].val = rowIds right i)
    (hkeys : ∀ e ∈ right, e.payload.val < buckets.val.length) :
    (if rawKey < buckets.len then do
      let row ← buckets.index_usize rawKey
      let remaining := row.len
      if (remaining != 0#usize) = true then ok (some (⟨entry.id, rawKey, remaining⟩ : Active))
      else ok none
    else ok none) ⦃ active =>
      ActiveAt buckets active ∧ pending buckets active = pairsFor entry right ⦄ := by
  split
  · rename_i hlt
    have hi : rawKey.val < buckets.val.length := by scalar_tac
    step with Vec.index_usize_spec buckets rawKey hi as ⟨row, hrow⟩
    have hids : row.val = rowIds right entry.payload.val := by rw [hrow, rows, hk]
    have hlook : buckets.val[rawKey.val]? = some row := by rw [List.getElem?_eq_getElem hi, hrow]
    split
    · rename_i hnz
      have hpos : 0 < row.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨⟨row, hlook, by simpa using hpos, by simp⟩, ?_⟩
      simp [pending, pairsFor, hlook, ← hids]
    · rename_i hz
      have he : row.val.length = 0 := by scalar_tac
      have hr := List.length_eq_zero_iff.mp he
      simp [WP.spec_ok, ActiveAt, pending, pairsFor, ← hids, hr]
  · rename_i hn
    have hg : buckets.val.length ≤ entry.payload.val := by scalar_tac
    simp [WP.spec_ok, ActiveAt, pending, pairsFor, rowIds_empty hkeys hg]

def reports : Step → List Candidate
  | .Match pair => [pair]
  | _ => []

def Effect (state next : Join) (left right : List Entry) (prior : List Candidate) : Step → Prop
  | .MissingPremise => False
  | .KeyLimit => next = state ∧ state.right_pos.val < right.length ∧
      ∃ e, right[state.right_pos.val]? = some e ∧ state.buckets.val.length ≤ e.payload.val
  | .CompleteSnapshot => next = state ∧ prior = expected left right ∧ todo state left right = 0
  | _ => todo next left right + 1 = todo state left right

structure TickAt (state next : Join) (left right : List Entry) (prior : List Candidate)
    (event : Step) : Prop where
  sameStore : next.store = state.store
  sameLeft : next.left = state.left
  sameRight : next.right = state.right
  sameCapacity : next.buckets.val.length = state.buckets.val.length
  cursor : CursorAt next left right (prior ++ reports event)
  effect : Effect state next left right prior event

private theorem indexed_next {state : Join} {left right : List Entry} {prior : List Candidate}
    (h : CursorAt state left right prior) (entry : Entry) (k : Usize)
    (hr : state.right_pos.val < right.length) (he : entry = right[state.right_pos.val])
    (hk : k.val = entry.payload.val) (hi : k.val < state.buckets.val.length)
    (newPos : Usize) (hp : newPos.val = state.right_pos.val + 1)
    (inserted : Vec Usize)
    (hv : inserted.val = state.buckets.val[k.val].val ++ [entry.id])
    (buckets : Vec (Vec Usize)) (hb : buckets.val = state.buckets.val.set k.val inserted) :
    TickAt state {state with right_pos := newPos, buckets} left right prior .IndexRight := by
  have hn : buckets.val.length = state.buckets.val.length := by simp [hb]
  have ha := h.phase hr
  have ht : right.take newPos.val = right.take state.right_pos.val ++ [entry] := by
    rw [hp, List.take_succ_eq_append_getElem hr, he]
  refine ⟨rfl, rfl, rfl, hn, ?_, ?_⟩
  · simp only [reports, List.append_nil]
    refine ⟨h.store, h.leftView, h.rightView, h.leftBound, by change newPos.val ≤ right.length; omega,
      ?_, ?_, fun _ => ha, ?_, ?_⟩
    · intro i his
      have hii : i < state.buckets.val.length := by simpa only [hn] using his
      change buckets.val[i].val = rowIds (right.take newPos.val) i
      simp only [hb, List.getElem_set, ht, rowIds, List.filter_append, List.map_append]
      by_cases hu : k.val = i
      · subst i
        simp only [ite_true, hv]
        have hprev := h.rows k.val hi
        simp only [rowIds] at hprev
        rw [hprev]
        simp [← hk]
      · simp [hu, h.rows i hii, rowIds, ← hk]
    · intro e hm
      change e ∈ right.take newPos.val at hm
      rw [ht, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · rw [hn]
        exact h.indexedKeys e hm
      · rw [hn, ← hk]
        exact hi
    · simp [ha, ActiveAt]
    · simpa [future, ha, pending] using h.ledger
  · simp [Effect, todo, future, ha, pending, hp]
    omega

private theorem read_left_next {state : Join} {left right : List Entry} {prior : List Candidate}
    (h : CursorAt state left right prior) (active : Option Active)
    (ha : state.active = none) (hl : state.left_pos.val < left.length)
    (hvalid : ActiveAt state.buckets active)
    (hload : pending state.buckets active = pairsFor left[state.left_pos.val] right)
    (position : Usize) (hp : position.val = state.left_pos.val + 1)
    (hr : ¬ state.right_pos.val < right.length) :
    TickAt state {state with left_pos := position, active} left right prior .ReadLeft := by
  have hf : future state left right =
      pending state.buckets active ++ expected (left.drop position.val) right := by
    unfold future
    rw [ha, pending, List.nil_append, List.drop_eq_getElem_cons hl, hp, expected, List.flatMap_cons, hload]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [reports, List.append_nil]
    refine ⟨h.store, h.leftView, h.rightView, by change position.val ≤ left.length; omega,
      h.rightBound, h.rows, h.indexedKeys, fun hb => (hr hb).elim, hvalid, ?_⟩
    have hh := h.ledger
    rw [hf] at hh
    exact hh
  · simp only [Effect, todo, hf]
    have he : future {state with left_pos := position, active} left right =
        pending state.buckets active ++ expected (left.drop position.val) right := rfl
    rw [he]
    omega

private theorem next_candidate {state : Join} {left right : List Entry} {prior : List Candidate}
    (h : CursorAt state left right prior) (hr : ¬ state.right_pos.val < right.length)
    (active next : Option Active) (hactive : state.active = active) (pair : Candidate)
    (ha : ActiveAt state.buckets next)
    (hpop : pending state.buckets active = pair :: pending state.buckets next) :
    TickAt state {state with active := next} left right prior (.Match pair) := by
  have hf : future state left right = pair :: future {state with active := next} left right := by
    simp [future, hactive, hpop]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · refine ⟨h.store, h.leftView, h.rightView, h.leftBound, h.rightBound, h.rows, h.indexedKeys,
      fun hb => (hr hb).elim, ha, ?_⟩
    simpa [reports, hf, List.append_assoc] using h.ledger
  · simp [Effect, todo, hf, Nat.add_assoc]

private theorem pending_pop (buckets : Vec (Vec Usize)) (a : Active) (row : Vec Usize)
    (hget : buckets.val[a.key.val]? = some row) (pos id : Usize)
    (hp : pos.val + 1 = a.remaining.val) (hi : pos.val < row.val.length)
    (hid : id = row.val[pos.val]) :
    let next := if pos = 0#usize then none else some {a with remaining := pos}
    ActiveAt buckets next ∧ pending buckets (some a) =
      (⟨a.left, id⟩ : Candidate) :: pending buckets next := by
  have ht : row.val.take a.remaining.val = row.val.take pos.val ++ [id] := by
    rw [← hp, List.take_succ_eq_append_getElem hi, hid]
  by_cases hzero : pos = 0#usize
  · simp [hzero, ActiveAt, pending, hget, ht]
  · have hpos : 0 < pos.val := by scalar_tac
    simp [hzero, ActiveAt, pending, hget, ht, hpos, Nat.le_of_lt hi]

private theorem complete_next {state : Join} {left right : List Entry} {prior : List Candidate}
    (h : CursorAt state left right prior) (hr : ¬ state.right_pos.val < right.length)
    (hl : ¬ state.left_pos.val < left.length) (ha : state.active = none) :
    TickAt state state left right prior .CompleteSnapshot := by
  have hf : future state left right = [] := by
    simp [future, ha, pending, List.drop_eq_nil_of_le (Nat.le_of_not_gt hl), expected]
  refine ⟨rfl, rfl, rfl, rfl, by simpa [reports] using h, rfl, ?_, ?_⟩
  · simpa [hf] using h.ledger
  · simp [todo, hf, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hr),
      Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hl)]

/-- The actual extracted tick implements one right index insertion, one
left row lookup, or one candidate. A capacity limit keeps the cursor and
identifies the unindexed premise. Completion yields exactly the captured
equijoin, including the ordering of repeated publications. -/
theorem tick_spec (state : Join) (left right : List Entry) (prior : List Candidate)
    (h : CursorAt state left right prior) :
    state.tick ⦃ event next => TickAt state next left right prior event ⦄ := by
  unfold snapshot_join.SnapshotJoin.tick
  dsimp only
  split
  · rename_i hr
    have hpos : state.right_pos.val < state.right.limit.val := hr
    have hi : state.right_pos.val < right.length := by rwa [h.rightView.length]
    step with snapshot_entry_spec state.store state.right.producer state.right_pos h.store as ⟨found, hf⟩
    have he : found = some right[state.right_pos.val] := by
      rw [hf, h.rightView.read_eq _ hpos, List.getElem?_eq_getElem hi]
    rw [he]
    step with UScalar.cast_inBounds_spec .Usize right[state.right_pos.val].payload (u32_fits_usize _)
      as ⟨key, hk⟩
    split
    · rename_i hge
      have hbad : state.buckets.val.length ≤ right[state.right_pos.val].payload.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨rfl, rfl, rfl, rfl, by simpa [reports] using h, rfl, hi, _,
        List.getElem?_eq_getElem hi, hbad⟩
    · rename_i hlt
      have hb : key.val < state.buckets.val.length := by scalar_tac
      step with Vec.index_mut_usize_spec state.buckets key hb as ⟨row, write, hrow, hwrite⟩
      have hrowLen : row.val.length ≤ state.right_pos.val := by
        rw [hrow, h.rows]
        exact (rowIds_length_le _ _).trans (by simp)
      have hroom : row.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec row right[state.right_pos.val].id hroom as ⟨inserted, hinsert⟩
      step with Usize.add_spec (x := state.right_pos) (y := 1#usize) (by scalar_tac) as ⟨new, hnew⟩
      exact indexed_next h _ key hi rfl hk hb new (by scalar_tac) inserted
        (by rw [hinsert, hrow]) (write inserted) (by rw [hwrite, Vec.set_val_eq])
  · rename_i hr
    have hright : ¬ state.right_pos.val < right.length := by rwa [h.rightView.length]
    split
    · rename_i ha
      split
      · rename_i hl
        have hpos : state.left_pos.val < state.left.limit.val := hl
        have hi : state.left_pos.val < left.length := by rwa [h.leftView.length]
        step with snapshot_entry_spec state.store state.left.producer state.left_pos h.store as ⟨found, hf⟩
        have he : found = some left[state.left_pos.val] := by
          rw [hf, h.leftView.read_eq _ hpos, List.getElem?_eq_getElem hi]
        rw [he]
        step with UScalar.cast_inBounds_spec .Usize left[state.left_pos.val].payload (u32_fits_usize _)
          as ⟨key, hk⟩
        have hre : state.right_pos.val = right.length := by have := h.rightBound; omega
        have hrows := h.rows
        rw [hre, List.take_length] at hrows
        have hkeys := h.indexedKeys
        rw [hre, List.take_length] at hkeys
        step with active_for_left state.buckets key left[state.left_pos.val] right hk hrows hkeys
          as ⟨active, hv, hload⟩
        step with Usize.add_spec (x := state.left_pos) (y := 1#usize) (by scalar_tac) as ⟨new, hnew⟩
        exact read_left_next h active ha hi hv hload new (by scalar_tac) hright
      · rename_i hl
        have hleft : ¬ state.left_pos.val < left.length := by rwa [h.leftView.length]
        rw [WP.spec_ok]
        exact complete_next h hright hleft ha
    · rename_i active ha
      have hv := h.active
      rw [ha] at hv
      obtain ⟨row, hget, hpositive, hlen⟩ := hv
      have hb : active.key.val < state.buckets.val.length :=
        (List.getElem?_eq_some_iff.mp hget).choose
      step with Usize.sub_spec (x := active.remaining) (y := 1#usize) (by scalar_tac) as ⟨pos, hpos, _⟩
      have hsum : pos.val + 1 = active.remaining.val := by scalar_tac
      step with Vec.index_usize_spec state.buckets active.key hb as ⟨chosen, hchosen⟩
      have he : chosen = row := by
        rw [List.getElem?_eq_getElem hb, ← hchosen] at hget
        exact Option.some.inj hget
      have hi : pos.val < chosen.val.length := by rw [he]; omega
      step with Vec.index_usize_spec chosen pos hi as ⟨id, hid⟩
      have hp := pending_pop state.buckets active row hget pos id hsum (he ▸ hi) (he ▸ hid)
      split
      · rename_i hz
        rw [ite_eq_left hz] at hp
        rw [WP.spec_ok]
        exact next_candidate h hright _ _ ha _ hp.1 hp.2
      · rename_i hz
        rw [ite_eq_right hz] at hp
        rw [WP.spec_ok]
        exact next_candidate h hright _ _ ha _ hp.1 hp.2

private theorem View.set_stream {store : Store} {range : Prefix} {entries : List Entry}
    (h : View store range entries) (producer : Usize) (hp : producer.val < store.streams.val.length)
    (stream : Stream)
    (hg : history store.catalog.val store.streams.val[producer.val] <+: history store.catalog.val stream) :
    View {store with streams := store.streams.set producer stream} range entries := by
  obtain ⟨old, hget, hlimit, hent⟩ := h
  by_cases hi : producer.val = range.producer.val
  · have hold := hget
    rw [← hi, List.getElem?_eq_getElem hp] at hold
    obtain rfl := (Option.some.inj hold).symm
    obtain ⟨later, he⟩ := hg
    have hlength := congrArg List.length he
    simp only [List.length_append, history_length] at hlength
    refine ⟨stream, ?_, by omega, ?_⟩
    · simp [Vec.set_val_eq, ← hi, List.getElem?_set_self hp]
    · rw [← he, List.take_append_of_le_length (by simpa using hlimit)]
      exact hent
  · refine ⟨old, ?_, hlimit, hent⟩
    simpa [Vec.set_val_eq, List.getElem?_set_ne hi] using hget

theorem View.publish {store grown : Store} {range : Prefix} {entries : List Entry}
    {producer id : Usize} {result : core.result.Result Unit producer_streams.StreamError}
    (h : View store range entries) (hp : PublishAt store producer id result grown) :
    View grown range entries := by
  unfold PublishAt at hp
  split at hp
  · rename_i hprod
    split at hp
    · dsimp only at hp
      split at hp
      · obtain ⟨stream, _, rfl, _, _, hh, _⟩ := hp
        exact h.set_stream producer hprod stream ⟨_, hh.symm⟩
      · exact hp.2.symm ▸ h
    · exact hp.2.symm ▸ h
  · exact hp.2.symm ▸ h

theorem View.reclaim {store compaction : Store} {range : Prefix} {entries : List Entry}
    {producer : Usize} {result : core.result.Result Unit producer_streams.StreamError}
    (h : View store range entries) (hp : StoreReclaimAt store producer result compaction) :
    View compaction range entries := by
  unfold StoreReclaimAt at hp
  split at hp
  · rename_i hprod
    obtain ⟨stream, _, rfl, _, hh⟩ := hp
    exact h.set_stream producer hprod stream ⟨[], by simpa using hh.symm⟩
  · exact hp.2.symm ▸ h

theorem publish_preserves (state : Join) (producer id : Usize) {left right : List Entry}
    {emitted : List Candidate} (h : CursorAt state left right emitted) :
    state.publish producer id ⦃ result next =>
      ∃ out, next = {state with store := out} ∧
        PublishAt state.store producer id result out ∧ CursorAt next left right emitted ⦄ := by
  unfold snapshot_join.SnapshotJoin.publish
  step with store_publish_preserves state.store producer id h.store as ⟨result, out, hs, hok⟩
  exact ⟨out, rfl, hs, hok, h.leftView.publish hs, h.rightView.publish hs,
    h.leftBound, h.rightBound, h.rows, h.indexedKeys, h.phase, h.active, h.ledger⟩

theorem reclaim_preserves (state : Join) (producer count : Usize) {left right : List Entry}
    {emitted : List Candidate} (h : CursorAt state left right emitted) :
    state.reclaim producer count ⦃ result next =>
      ∃ out, next = {state with store := out} ∧
        StoreReclaimAt state.store producer result out ∧ CursorAt next left right emitted ⦄ := by
  unfold snapshot_join.SnapshotJoin.reclaim
  step with store_reclaim_preserves state.store producer count h.store as ⟨result, out, hs, hok⟩
  exact ⟨out, rfl, hs, hok, h.leftView.reclaim hs, h.rightView.reclaim hs,
    h.leftBound, h.rightBound, h.rows, h.indexedKeys, h.phase, h.active, h.ledger⟩

theorem View.resolves {store : Store} {range : Prefix} {entries : List Entry} {entry : Entry}
    (h : View store range entries) (hs : StoreOK store) (he : entry ∈ entries) :
    resolve store.catalog.val entry.id = entry := by
  obtain ⟨stream, hget, _, rfl⟩ := h
  have hp := (List.getElem?_eq_some_iff.mp hget).choose
  have hi := List.getElem?_eq_getElem hp
  have heq : store.streams.val[range.producer.val] = stream := by
    rw [hget] at hi
    exact (Option.some.inj hi).symm
  have hvalid : StreamOK store.catalog.val stream := heq ▸ hs.streams _ hp
  have hmem := List.mem_of_mem_take he
  simp only [history, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨id, _, rfl⟩ | hmem
  · rfl
  · exact hvalid.payload _ hmem

theorem CursorAt.sound_ids {state : Join} {left right : List Entry} {emitted : List Candidate}
    (h : CursorAt state left right emitted) {pair : Candidate} (hp : pair ∈ emitted) :
    ∃ l ∈ left, ∃ r ∈ right, l = resolve state.store.catalog.val pair.left ∧
      r = resolve state.store.catalog.val pair.right ∧ r.payload = l.payload := by
  obtain ⟨l, hl, r, hr, hk, rfl⟩ := h.sound hp
  exact ⟨l, hl, r, hr, (h.leftView.resolves h.store hl).symm,
    (h.rightView.resolves h.store hr).symm, hk⟩

inductive Stop where
  | fuel
  | keyCapacity
  | missingPremise
  | complete

def stopOf : Step → Option Stop
  | .CompleteSnapshot => some .complete
  | .KeyLimit => some .keyCapacity
  | .MissingPremise => some .missingPremise
  | _ => none

structure Observation where
  pairs : List Candidate
  stop : Stop
  state : Join

/-- Observe successive calls to the actual extracted Rust tick. -/
def observe : Join → Nat → Result Observation
  | state, 0 => ok ⟨[], .fuel, state⟩
  | state, fuel + 1 => do
    let (event, next) ← state.tick
    match stopOf event with
    | some stop => ok ⟨[], stop, next⟩
    | none =>
      let out ← observe next fuel
      ok {out with pairs := reports event ++ out.pairs}

theorem observe_complete (state : Join) (left right : List Entry) (emitted : List Candidate)
    (h : CursorAt state left right emitted)
    (hkeys : ∀ entry ∈ right, entry.payload.val < state.buckets.val.length)
    (fuel : Nat) (hbudget : todo state left right < fuel) :
    observe state fuel ⦃ out =>
      out.stop = .complete ∧ emitted ++ out.pairs = expected left right ⦄ := by
  induction fuel generalizing state emitted with
  | zero => omega
  | succ fuel ih =>
    rw [observe]
    step with tick_spec state left right emitted h as ⟨event, next, ht⟩
    have follow
        (hdec : todo next left right + 1 = todo state left right) :
        (do let out ← observe next fuel
            ok {out with pairs := reports event ++ out.pairs}) ⦃ out =>
          out.stop = .complete ∧ emitted ++ out.pairs = expected left right ⦄ := by
      have hkeys' : ∀ entry ∈ right, entry.payload.val < next.buckets.val.length := by
        rw [ht.sameCapacity]
        exact hkeys
      step with ih next (emitted ++ reports event) ht.cursor hkeys' (by omega) as ⟨out, hs, hp⟩
      exact ⟨hs, by simpa only [List.append_assoc] using hp⟩
    cases event with
    | MissingPremise => exact False.elim ht.effect
    | KeyLimit =>
      obtain ⟨_, _, entry, he, hk⟩ := ht.effect
      exact False.elim (Nat.not_lt_of_ge hk (hkeys entry (List.mem_of_getElem? he)))
    | CompleteSnapshot =>
      exact (WP.spec_ok _).mpr ⟨rfl, by simpa using ht.effect.2.1⟩
    | IndexRight => exact follow ht.effect
    | ReadLeft => exact follow ht.effect
    | Match pair => exact follow ht.effect

theorem CursorAt.initial_work {state : Join} {left right : List Entry}
    (hl : state.left_pos = 0#usize) (hr : state.right_pos = 0#usize) (ha : state.active = none) :
    todo state left right = right.length + left.length + (expected left right).length := by
  simp [todo, future, hl, hr, ha, pending]

def payloadEquijoin (keys : Nat) : RwLog.Optimized.SnapshotJoin.Plan (Fin keys) Unit keys :=
  ⟨id, id, fun _ _ => some ()⟩

def entryCoordinates (entry : Entry) : Nat × Nat :=
  (entry.id.val, entry.payload.val)

def pairCoordinates (pair : Candidate) : Nat × Nat :=
  (pair.left.val, pair.right.val)

def logicalCoordinates {facts keys : Nat}
    (entry : RwLog.Optimized.ProducerStreams.Entry (Fin keys) facts) : Nat × Nat :=
  (entry.1.val, entry.2.val)

def logicalPair {facts : Nat} (pair : RwLog.Optimized.SnapshotJoin.Attempt Unit facts) : Nat × Nat :=
  (pair.left.val, pair.right.val)

private def pairsByKey (left right : List (Nat × Nat)) : List (Nat × Nat) :=
  left.flatMap fun entry =>
    ((right.filter (fun r => r.2 == entry.2)).reverse).map fun r => (entry.1, r.1)

private theorem expected_coordinates (left right : List Entry) :
    (expected left right).map pairCoordinates =
      pairsByKey (left.map entryCoordinates) (right.map entryCoordinates) := by
  simp [expected, pairsFor, rowIds, pairsByKey, entryCoordinates, pairCoordinates,
    List.map_flatMap, List.flatMap_map, List.filter_map, Function.comp_def]

private theorem logical_coordinates {facts keys : Nat}
    (left right : List (RwLog.Optimized.ProducerStreams.Entry (Fin keys) facts)) :
    (RwLog.Optimized.SnapshotJoin.expected (payloadEquijoin keys) left right).map logicalPair =
      pairsByKey (left.map logicalCoordinates) (right.map logicalCoordinates) := by
  have hkey (a b : Fin keys) : (a == b) = (a.val == b.val) := by
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff]
  simp [RwLog.Optimized.SnapshotJoin.expected, RwLog.Optimized.SnapshotJoin.rightRow,
    RwLog.Optimized.SnapshotJoin.Plan.attempt, payloadEquijoin, pairsByKey, logicalPair,
    logicalCoordinates, List.map_flatMap, List.flatMap_map, List.filter_map, Function.comp_def, hkey]

/-- The native ordered report agrees with the pure snapshot join when both
models describe the same selected producer positions and fact IDs. -/
theorem expected_refines_snapshot {facts keys : Nat} (left right : List Entry)
    (l r : List (RwLog.Optimized.ProducerStreams.Entry (Fin keys) facts))
    (hl : left.map entryCoordinates = l.map logicalCoordinates)
    (hr : right.map entryCoordinates = r.map logicalCoordinates) :
    (expected left right).map pairCoordinates =
      (RwLog.Optimized.SnapshotJoin.expected (payloadEquijoin keys) l r).map logicalPair := by
  rw [expected_coordinates, logical_coordinates, hl, hr]

end RwLogVerified.SnapshotJoin
