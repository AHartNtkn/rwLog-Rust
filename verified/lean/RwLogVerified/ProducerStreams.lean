import RwLog.Optimized.ProducerStreams
import RwlogCore.Funs

/-!
# Native producer-stream replay

The stream's logical history contains the catalog payload for every retained
ID followed by the live payloads. Reclamation keeps that ordered history, and
the native reader probes its selected interval using direct array indices.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.ProducerStreams

open producer_streams (Batch Entry Prefix Reader Restriction Stream StreamError)

def resolve (catalog : List U32) (id : Usize) : Entry :=
  ⟨id, catalog[id.val]?.getD 0#u32⟩

def history (catalog : List U32) (stream : Stream) : List Entry :=
  stream.retained.val.map (resolve catalog) ++ stream.live.val

def frontier (stream : Stream) : Nat := stream.retained.val.length + stream.live.val.length

@[simp] theorem history_length (catalog : List U32) (stream : Stream) :
    (history catalog stream).length = frontier stream := by simp [history, frontier]

structure StreamOK (catalog : List U32) (stream : Stream) : Prop where
  retained : ∀ id ∈ stream.retained.val, id.val < catalog.length
  live : ∀ entry ∈ stream.live.val, entry.id.val < catalog.length
  payload : ∀ entry ∈ stream.live.val, resolve catalog entry.id = entry
  bounded : frontier stream ≤ Usize.max

private theorem append_ids_loop_spec (retained : Vec Usize) (live : Vec Entry) (moved : Usize)
    (hm : moved.val ≤ live.val.length) (hroom : retained.val.length + moved.val ≤ Usize.max) :
    producer_streams.reclaim_prefix_loop0 retained live moved 0#usize ⦃ ids index =>
      ids.val = retained.val ++ (live.val.take moved.val).map Entry.id ∧ index.val = moved.val ⦄ := by
  unfold producer_streams.reclaim_prefix_loop0
  apply loop.spec_decr_nat (fun state : Vec Usize × Usize => moved.val - state.2.val)
    (fun state => state.2.val ≤ moved.val ∧
      state.1.val = retained.val ++ (live.val.take state.2.val).map Entry.id)
  · rintro ⟨ids, index⟩ ⟨hi, hr⟩
    unfold producer_streams.reclaim_prefix_loop0.body
    dsimp only at hi hr ⊢
    split
    · rename_i hlt
      have hsmall : index.val < moved.val := by scalar_tac
      have hin : index.val < live.val.length := by scalar_tac
      step with Vec.index_usize_spec live index hin as ⟨entry, he⟩
      have hcap : ids.val.length < Usize.max := by
        simp only [hr, List.length_append, List.length_map, List.length_take, Nat.min_eq_left hin.le]
        omega
      step with Vec.push_spec ids entry.id hcap as ⟨more, hmore⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hval : next.val = index.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hval, List.take_succ_eq_append_getElem hin, ← he, List.map_append, List.map_cons,
        List.map_nil, ← List.append_assoc, ← hr, hmore]
    · rename_i hge
      have hval : index.val = moved.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa only [hval] using hr, hval⟩
  · simp

private theorem retain_live_loop_spec (live : Vec Entry) (start : Usize)
    (hstart : start.val ≤ live.val.length) :
    producer_streams.reclaim_prefix_loop1 live start (Vec.new Entry) ⦃ tail =>
      tail.val = live.val.drop start.val ⦄ := by
  unfold producer_streams.reclaim_prefix_loop1
  apply loop.spec_decr_nat (fun state : Usize × Vec Entry => live.val.length - state.1.val)
    (fun state => start.val ≤ state.1.val ∧ state.1.val ≤ live.val.length ∧
      state.2.val = (live.val.drop start.val).take (state.1.val - start.val))
  · rintro ⟨index, tail⟩ ⟨hlo, hhi, ht⟩
    unfold producer_streams.reclaim_prefix_loop1.body
    dsimp only at hlo hhi ht ⊢
    split
    · rename_i hlt
      have hin : index.val < live.val.length := by scalar_tac
      step with Vec.index_usize_spec live index hin as ⟨entry, he⟩
      have hcap : tail.val.length < Usize.max := by
        simp only [ht, List.length_take, List.length_drop]
        have : live.val.length ≤ Usize.max := by scalar_tac
        omega
      step with Vec.push_spec tail entry hcap as ⟨more, hmore⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hval : next.val = index.val + 1 := by scalar_tac
      have hd : index.val - start.val < (live.val.drop start.val).length := by
        rw [List.length_drop]
        omega
      have hv : (live.val.drop start.val)[index.val - start.val] = entry := by
        rw [List.getElem_drop]
        have hindex : start.val + (index.val - start.val) = index.val := by omega
        simp only [hindex, ← he]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hmore, ht, show next.val - start.val = (index.val - start.val) + 1 by omega,
        List.take_succ_eq_append_getElem hd, hv]
    · rename_i hge
      have hend : index.val = live.val.length := by scalar_tac
      rw [WP.spec_ok]
      change tail.val = live.val.drop start.val
      rw [ht, hend, ← List.length_drop, List.take_length]
  · simp [hstart]

private theorem reclaim_at (stream : Stream) (count moved : Usize)
    (hm : moved.val = min count.val stream.live.val.length) (hroom : frontier stream ≤ Usize.max) :
    (if moved = 0#usize then ok stream else do
      let (ids, index) ← producer_streams.reclaim_prefix_loop0 stream.retained stream.live moved 0#usize
      let live ← producer_streams.reclaim_prefix_loop1 stream.live index (Vec.new Entry)
      ok (⟨ids, live⟩ : Stream)) ⦃ out =>
      out.retained.val = stream.retained.val ++ (stream.live.val.take count.val).map Entry.id ∧
        out.live.val = stream.live.val.drop count.val ⦄ := by
  have hle : moved.val ≤ stream.live.val.length := by omega
  have htake : stream.live.val.take moved.val = stream.live.val.take count.val := by
    rw [hm]
    by_cases hc : count.val ≤ stream.live.val.length
    · simp [Nat.min_eq_left hc]
    · rw [Nat.min_eq_right (by omega : stream.live.val.length ≤ count.val), List.take_length,
        List.take_of_length_le (by omega : stream.live.val.length ≤ count.val)]
  have hdrop : stream.live.val.drop moved.val = stream.live.val.drop count.val := by
    rw [hm]
    by_cases hc : count.val ≤ stream.live.val.length
    · simp [Nat.min_eq_left hc]
    · simp [Nat.min_eq_right (by omega : stream.live.val.length ≤ count.val),
        List.drop_eq_nil_of_le (by omega : stream.live.val.length ≤ count.val)]
  split
  · rename_i hzero
    rw [WP.spec_ok]
    simpa [hzero] using And.intro (congrArg (fun xs : List Entry => stream.retained.val ++ xs.map Entry.id)
      htake.symm) hdrop
  · have hcap : stream.retained.val.length + moved.val ≤ Usize.max := by unfold frontier at hroom; omega
    step with append_ids_loop_spec stream.retained stream.live moved hle hcap as ⟨ids, index, hids, hi⟩
    step with retain_live_loop_spec stream.live index (by omega) as ⟨live, hl⟩
    exact ⟨by rw [hids, htake], by rw [hl, hi, hdrop]⟩

/-- Reclamation changes only the buffer split and retains the moved IDs in
their original order. -/
theorem reclaim_prefix_spec (stream : Stream) (count : Usize) (hroom : frontier stream ≤ Usize.max) :
    producer_streams.reclaim_prefix stream count ⦃ out =>
      out.retained.val = stream.retained.val ++ (stream.live.val.take count.val).map Entry.id ∧
        out.live.val = stream.live.val.drop count.val ⦄ := by
  unfold producer_streams.reclaim_prefix
  by_cases hlt : count < stream.live.len
  · simp only [hlt, ↓reduceIte, bind_ok]
    apply reclaim_at _ count count _ hroom
    have : count.val < stream.live.val.length := by scalar_tac
    exact (Nat.min_eq_left this.le).symm
  · simp only [hlt, ↓reduceIte, bind_ok]
    apply reclaim_at _ count stream.live.len _ hroom
    have : stream.live.val.length ≤ count.val := by scalar_tac
    rw [Nat.min_eq_right this]
    simp

theorem reclaim_history (catalog : List U32) (stream : Stream) (count : Usize)
    (h : StreamOK catalog stream) :
    producer_streams.reclaim_prefix stream count ⦃ out =>
      StreamOK catalog out ∧ history catalog out = history catalog stream ⦄ := by
  step with reclaim_prefix_spec stream count h.bounded as ⟨out, hr, hl⟩
  have hmap : ((stream.live.val.take count.val).map Entry.id).map (resolve catalog) =
      stream.live.val.take count.val := by
    rw [List.map_map]
    calc
      _ = (stream.live.val.take count.val).map id :=
        List.map_congr_left (fun entry he => h.payload entry (List.mem_of_mem_take he))
      _ = _ := List.map_id _
  have hist : history catalog out = history catalog stream := by
    simp only [history, hr, hl, List.map_append, hmap, List.append_assoc, List.take_append_drop]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hist⟩
  · intro id hid
    rw [hr, List.mem_append] at hid
    rcases hid with hid | hid
    · exact h.retained _ hid
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hid
      exact h.live _ (List.mem_of_mem_take he)
  · intro entry he
    rw [hl] at he
    exact h.live _ (List.mem_of_mem_drop he)
  · intro entry he
    rw [hl] at he
    exact h.payload _ (List.mem_of_mem_drop he)
  · rw [← history_length catalog, hist, history_length]
    exact h.bounded

def accepts (r : Restriction) (payload : U32) : Bool :=
  match r with
  | .Any => true
  | .Equals p => decide (payload = p)

structure Delivery where
  seen : List Bool
  entries : List Entry
  idChecks : Nat

def consumeOne (r : Restriction) (seen : List Bool) (entry : Entry) : Delivery :=
  if accepts r entry.payload then
    if seen[entry.id.val]?.getD false then ⟨seen, [], 1⟩
    else ⟨seen.set entry.id.val true, [entry], 1⟩
  else ⟨seen, [], 0⟩

def consume (r : Restriction) (seen : List Bool) : List Entry → Delivery
  | [] => ⟨seen, [], 0⟩
  | entry :: tail =>
    let first := consumeOne r seen entry
    let rest := consume r first.seen tail
    ⟨rest.seen, first.entries ++ rest.entries, first.idChecks + rest.idChecks⟩

private theorem consumeOne_bounds (r : Restriction) (seen : List Bool) (entry : Entry) :
    (consumeOne r seen entry).seen.length = seen.length ∧
      (consumeOne r seen entry).entries.length ≤ 1 ∧ (consumeOne r seen entry).idChecks ≤ 1 := by
  unfold consumeOne
  split
  · split <;> simp
  · simp

private theorem probe_spec (catalog : Slice U32) (stream : Stream) (cut pos rp lp : Usize)
    (h : StreamOK catalog.val stream) (hc : cut.val = stream.retained.val.length)
    (hp : pos.val < frontier stream) (hr : rp.val < Usize.max) (hl : lp.val < Usize.max) :
    (if pos < cut then do
      let id ← stream.retained.index_usize pos
      let rp' ← rp + 1#usize
      let word ← Slice.index_usize catalog id
      ok (rp', lp, (⟨id, word⟩ : Entry))
    else do
      let lp' ← lp + 1#usize
      let index ← pos - cut
      let e ← stream.live.index_usize index
      ok (rp, lp', e)) ⦃ rp' lp' entry =>
        entry = (history catalog.val stream)[pos.val]'(by simpa using hp) ∧
        rp'.val = rp.val + (if pos.val < cut.val then 1 else 0) ∧
        lp'.val = lp.val + (if pos.val < cut.val then 0 else 1) ⦄ := by
  split
  · rename_i hlt
    have hpos : pos.val < cut.val := by scalar_tac
    have hin : pos.val < stream.retained.val.length := by omega
    step with Vec.index_usize_spec stream.retained pos hin as ⟨id, hid⟩
    step with Usize.add_spec (x := rp) (y := 1#usize) (by scalar_tac) as ⟨new, hnew⟩
    have hb := h.retained id (hid ▸ List.getElem_mem hin)
    step with Slice.index_usize_spec catalog id hb as ⟨word, hword⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold history
      rw [List.getElem_append_left (by simpa using hin), List.getElem_map, ← hid]
      simp only [resolve, List.getElem?_eq_getElem hb, Option.getD_some, hword]
    · simp only [hpos, ↓reduceIte]; scalar_tac
    · simp [hpos]
  · rename_i hge
    have hpos : cut.val ≤ pos.val := by scalar_tac
    step with Usize.add_spec (x := lp) (y := 1#usize) (by scalar_tac) as ⟨new, hnew⟩
    step with Usize.sub_spec (x := pos) (y := cut) (by scalar_tac) as ⟨index, hindex⟩
    have heq : index.val = pos.val - cut.val := by scalar_tac
    have hin : index.val < stream.live.val.length := by unfold frontier at hp; omega
    step with Vec.index_usize_spec stream.live index hin as ⟨entry, hentry⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold history
      rw [List.getElem_append_right (by simpa using show stream.retained.val.length ≤ pos.val by omega)]
      simpa only [List.length_map, ← hc, ← heq] using hentry
    · simp [Nat.not_lt.mpr hpos]
    · simp only [Nat.not_lt.mpr hpos, ↓reduceIte]; scalar_tac

private theorem accumulate_spec (r : Restriction) (entry : Entry) (seen : Vec Bool)
    (prior : Vec Entry) (checks : Usize) (hi : entry.id.val < seen.val.length)
    (hp : prior.val.length < Usize.max) (hc : checks.val < Usize.max) :
    (do
      let b ← producer_streams.accepts r entry.payload
      if b then do
        let next ← checks + 1#usize
        let had ← seen.index_usize entry.id
        let (out, entries) ← if had then ok (seen, prior) else do
          let (_, update) ← seen.index_mut_usize entry.id
          let added ← prior.push entry
          ok (update true, added)
        ok (out, entries, next)
      else ok (seen, prior, checks)) ⦃ out entries next =>
        out.val = (consumeOne r seen.val entry).seen ∧
        entries.val = prior.val ++ (consumeOne r seen.val entry).entries ∧
        next.val = checks.val + (consumeOne r seen.val entry).idChecks ⦄ := by
  have ha : producer_streams.accepts r entry.payload = ok (accepts r entry.payload) := by
    cases r <;> rfl
  rw [ha]
  simp only [bind_ok]
  split
  · rename_i hy
    step with Usize.add_spec (x := checks) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
    step with Vec.index_usize_spec seen entry.id hi as ⟨had, hhad⟩
    cases had
    · simp only [Bool.false_eq_true, ↓reduceIte]
      step with Vec.index_mut_usize_spec seen entry.id hi as ⟨x, _, hu⟩
      obtain ⟨_, update⟩ := x
      simp only at hu ⊢
      step with Vec.push_spec prior entry hp as ⟨added, hadded⟩
      simp only [consumeOne, hy, ↓reduceIte, List.getElem?_eq_getElem hi, ← hhad, Option.getD_some,
        Bool.false_eq_true]
      refine ⟨by rw [hu, Vec.set_val_eq], hadded, by scalar_tac⟩
    · simp only [consumeOne, hy, List.getElem?_eq_getElem hi, ← hhad, Option.getD_some, ↓reduceIte,
        bind_ok, uncurry_apply_pair, WP.spec_ok, List.append_nil]
      exact ⟨rfl, rfl, by scalar_tac⟩
  · rename_i hn
    simp [consumeOne, hn, WP.spec_ok]

private theorem history_id_bound (catalog : List U32) (stream : Stream) (h : StreamOK catalog stream)
    {entry : Entry} (he : entry ∈ history catalog stream) : entry.id.val < catalog.length := by
  rw [history, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨id, hi, rfl⟩ := List.mem_map.1 he
    exact h.retained _ hi
  · exact h.live _ he

def window (entries : List Entry) (start stop : Nat) : List Entry := (entries.drop start).take (stop - start)

private theorem window_cons (entries : List Entry) (start stop : Nat) (hs : start < stop)
    (he : stop ≤ entries.length) :
    window entries start stop = entries[start]'(hs.trans_le he) :: window entries (start + 1) stop := by
  unfold window
  rw [List.drop_eq_getElem_cons (hs.trans_le he),
    show stop - start = stop - (start + 1) + 1 by omega, List.take_succ_cons]

def retainedCount (cut start stop : Nat) : Nat := min cut stop - min cut start

def liveCount (cut start stop : Nat) : Nat := (stop - cut) - (start - cut)

private theorem retainedCount_step (cut start pos : Nat) (h : start ≤ pos) :
    retainedCount cut start (pos + 1) = retainedCount cut start pos + (if pos < cut then 1 else 0) := by
  unfold retainedCount
  split <;> omega

private theorem liveCount_step (cut start pos : Nat) (h : start ≤ pos) :
    liveCount cut start (pos + 1) = liveCount cut start pos + (if pos < cut then 0 else 1) := by
  unfold liveCount
  split <;> omega

/-- Native replay folds exactly the requested history interval. IDs already
seen by the subscriber are suppressed, and each measured probe is charged
to its retained or live part. -/
theorem read_loop_spec (catalog : Slice U32) (stream : Stream) (r : Restriction) (seen : Vec Bool)
    (cut start stop : Usize) (h : StreamOK catalog.val stream) (hc : cut.val = stream.retained.val.length)
    (hs : start.val ≤ stop.val) (he : stop.val ≤ frontier stream) (hm : seen.val.length = catalog.val.length) :
    let expected := consume r seen.val (window (history catalog.val stream) start.val stop.val)
    producer_streams.read_prefix_loop catalog stream.retained stream.live r seen cut stop start
      (Vec.new Entry) 0#usize 0#usize 0#usize ⦃ seen' entries rp lp checks =>
      seen'.val = expected.seen ∧ entries.val = expected.entries ∧
        rp.val = retainedCount cut.val start.val stop.val ∧ lp.val = liveCount cut.val start.val stop.val ∧
        checks.val = expected.idChecks ⦄ := by
  let known := history catalog.val stream
  let expected := consume r seen.val (window known start.val stop.val)
  let State := Vec Bool × Usize × Vec Entry × Usize × Usize × Usize
  let I : State → Prop := fun (bits, pos, out, rp, lp, checks) =>
     start.val ≤ pos.val ∧ pos.val ≤ stop.val ∧ bits.val.length = catalog.val.length ∧
     out.val.length ≤ pos.val - start.val ∧ checks.val ≤ pos.val - start.val ∧
     rp.val = retainedCount cut.val start.val pos.val ∧ lp.val = liveCount cut.val start.val pos.val ∧
     let rest := consume r bits.val (window known pos.val stop.val)
     rest.seen = expected.seen ∧ out.val ++ rest.entries = expected.entries ∧
       checks.val + rest.idChecks = expected.idChecks
  unfold producer_streams.read_prefix_loop
  apply loop.spec_decr_nat (fun state : State => stop.val - state.2.1.val) I
  · rintro ⟨bits, pos, out, rp, lp, checks⟩
      ⟨hlo, hhi, hbits, hout, hchecks, hrp, hlp, hsOut, heOut, hcOut⟩
    unfold producer_streams.read_prefix_loop.body
    dsimp only at hlo hhi hbits hout hchecks hrp hlp hsOut heOut hcOut ⊢
    split
    · rename_i hlt
      have hstop : pos.val < stop.val := by scalar_tac
      have hmax := h.bounded
      have rpmax : rp.val < Usize.max := by unfold retainedCount at hrp; omega
      have lpmax : lp.val < Usize.max := by unfold liveCount at hlp; omega
      step with probe_spec catalog stream cut pos rp lp h hc (by omega) rpmax lpmax
        as ⟨rp', lp', entry, hentry, hrp', hlp'⟩
      have hin : entry ∈ known := by
        rw [hentry]
        exact List.getElem_mem _
      have hid : entry.id.val < bits.val.length := hbits.symm ▸ history_id_bound catalog.val stream h hin
      have hexec : (do
          let b ← producer_streams.accepts r entry.payload
          if b then do
            let next ← checks + 1#usize
            let had ← bits.index_usize entry.id
            let (out, entries) ← if had then ok (bits, out) else do
              let (_, update) ← bits.index_mut_usize entry.id
              let added ← out.push entry
              ok (update true, added)
            ok (out, entries, next)
          else ok (bits, out, checks)) ⦃ bits' out' checks' =>
          bits'.val = (consumeOne r bits.val entry).seen ∧
          out'.val = out.val ++ (consumeOne r bits.val entry).entries ∧
          checks'.val = checks.val + (consumeOne r bits.val entry).idChecks ⦄ :=
        accumulate_spec r entry bits out checks hid (by omega) (by omega)
      rw [← Aeneas.Std.bind_assoc]
      apply WP.spec_bind hexec
      rintro ⟨bits', out', checks'⟩ ⟨hb', ho', hch'⟩
      step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = pos.val + 1 := by scalar_tac
      have hwindow := window_cons known pos.val stop.val hstop (by simpa [known] using he)
      have heq : window known pos.val stop.val = entry :: window known next.val stop.val := by
        have hpoint : known[pos.val]'(by simpa [known] using show pos.val < frontier stream by omega) = entry :=
          hentry.symm
        rwa [hpoint, ← hnext] at hwindow
      have hb := consumeOne_bounds r bits.val entry
      refine ⟨⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [hb', hb.1, hbits]
      · rw [ho', List.length_append]
        have := hb.2.1
        omega
      · have := hb.2.2
        omega
      · rw [hrp', hrp, hnext, retainedCount_step _ _ _ hlo]
      · rw [hlp', hlp, hnext, liveCount_step _ _ _ hlo]
      · rw [heq] at hsOut
        simpa only [consume, hb'] using hsOut
      · rw [heq] at heOut
        simpa only [consume, hb', ho', List.append_assoc] using heOut
      · rw [heq] at hcOut
        simpa only [consume, hb', hch', Nat.add_assoc] using hcOut
    · rename_i hge
      have hend : pos.val = stop.val := by scalar_tac
      have hz : window known stop.val stop.val = [] := by simp [window]
      rw [WP.spec_ok]
      simp only [hend, hz, consume, List.append_nil, Nat.add_zero] at hsOut heOut hcOut
      exact ⟨hsOut, heOut, by simpa only [hend] using hrp, by simpa only [hend] using hlp, hcOut⟩
  · exact ⟨le_rfl, hs, hm, by simp, by simp, by simp [retainedCount], by simp [liveCount],
      rfl, by simp [expected], by simp [expected]⟩

def endCursor (stream : Stream) (cursor budget : Nat) : Nat :=
  cursor + min budget (frontier stream - cursor)

structure BatchAt (catalog : List U32) (stream : Stream) (reader : Reader)
    (producer : Usize) (cursor budget : Nat) (batch : Batch) (reader' : Reader) : Prop where
  next : batch.next_cursor.val = endCursor stream cursor budget
  restriction : reader'.restriction = reader.restriction
  positions : reader'.cursors.val = reader.cursors.val.set producer.val batch.next_cursor
  delivery :
    let delivery := consume reader.restriction reader.seen.val
      (window (history catalog stream) cursor (endCursor stream cursor budget))
    batch.entries.val = delivery.entries ∧ reader'.seen.val = delivery.seen ∧
      batch.work.id_checks.val = delivery.idChecks
  retained : batch.work.retained_probes.val = retainedCount stream.retained.val.length cursor batch.next_cursor.val
  live : batch.work.live_probes.val = liveCount stream.retained.val.length cursor batch.next_cursor.val
  returned : batch.work.returned.val = batch.entries.val.length
  lookups : batch.work.stream_lookups.val = 1 ∧ batch.work.reader_lookups.val = 1 ∧ batch.work.cursor_lookups.val = 1

inductive PrefixAt (catalog : List U32) (stream : Stream) (reader : Reader)
    (producer cursor budget : Usize) : core.result.Result Prefix StreamError → Reader → Prop where
  | invalid (h : frontier stream < cursor.val ∨ reader.cursors.val[producer.val]? ≠ some cursor) :
      PrefixAt catalog stream reader producer cursor budget (.Err .InvalidCursor) reader
  | complete {batch : Batch} {reader' : Reader}
      (h : BatchAt catalog stream reader producer cursor.val budget.val batch reader')
      (frontier : batch.next_cursor.val = frontier stream) :
      PrefixAt catalog stream reader producer cursor budget (.Ok (.CompletePrefix batch)) reader'
  | more {batch : Batch} {reader' : Reader}
      (h : BatchAt catalog stream reader producer cursor.val budget.val batch reader')
      (before : batch.next_cursor.val < frontier stream) :
      PrefixAt catalog stream reader producer cursor budget (.Ok (.More batch)) reader'

private theorem read_count_spec (budget available : Usize) :
    (if budget < available then ok budget else ok available) ⦃ count =>
      count.val = min budget.val available.val ⦄ := by
  split
  · rename_i h
    rw [WP.spec_ok, Nat.min_eq_left (by scalar_tac)]
  · rename_i h
    rw [WP.spec_ok, Nat.min_eq_right (by scalar_tac)]

/-- The returned cursor is bounded by the producer frontier and matching the
caller checkpoint is required before any scan or mutation. -/
theorem read_prefix_spec (catalog : Slice U32) (stream : Stream) (reader : Reader)
    (producer cursor budget : Usize) (h : StreamOK catalog.val stream)
    (hp : producer.val < reader.cursors.val.length) (hm : reader.seen.val.length = catalog.val.length) :
    producer_streams.read_prefix catalog stream reader producer cursor budget ⦃ result reader' =>
      PrefixAt catalog.val stream reader producer cursor budget result reader' ⦄ := by
  unfold producer_streams.read_prefix
  have hcap := h.bounded
  have hbound : stream.retained.len.val + stream.live.len.val ≤ Usize.max := by
    simpa [frontier] using hcap
  step with Usize.add_spec (x := stream.retained.len) (y := stream.live.len) hbound as ⟨size, hsize⟩
  have hsize' : size.val = frontier stream := by
    unfold frontier
    scalar_tac
  split
  · rename_i hout
    rw [WP.spec_ok]
    apply PrefixAt.invalid (Or.inl ?_)
    rw [← hsize']
    scalar_tac
  · rename_i hin
    have hcursor : cursor.val ≤ size.val := by scalar_tac
    step with Vec.index_usize_spec reader.cursors producer hp as ⟨recorded, hrecorded⟩
    split
    · rename_i hstale
      rw [WP.spec_ok]
      apply PrefixAt.invalid (Or.inr ?_)
      rw [List.getElem?_eq_getElem hp, ← hrecorded]
      intro e
      have he := Option.some.inj e
      simp [he] at hstale
    · step with Usize.sub_spec (x := size) (y := cursor) (by scalar_tac) as ⟨available, havailable⟩
      step with read_count_spec budget available as ⟨count, hcount⟩
      have hcount' : count.val ≤ size.val - cursor.val := by scalar_tac
      have hroom : cursor.val + count.val ≤ Usize.max := by omega
      step with Usize.add_spec (x := cursor) (y := count) hroom as ⟨stop, hstop⟩
      have hstop' : stop.val = endCursor stream cursor.val budget.val := by
        unfold endCursor
        rw [← hsize']
        scalar_tac
      have hvalid : cursor.val ≤ stop.val ∧ stop.val ≤ frontier stream := by
        constructor <;> scalar_tac
      step with read_loop_spec catalog stream reader.restriction reader.seen stream.retained.len cursor stop
        h (by simp) hvalid.1 hvalid.2 hm as ⟨seen', es, rp, lp, checks, hseen, hentries, hrp, hlp, hchecks⟩
      step with Vec.index_mut_usize_spec reader.cursors producer hp as ⟨_, update, _, hpos⟩
      let work : producer_streams.Work := ⟨1#usize, 1#usize, 1#usize, rp, lp, checks, es.len⟩
      let batch : Batch := ⟨es, stop, work⟩
      let reader' : Reader := { reader with cursors := update stop, seen := seen' }
      have hout : BatchAt catalog.val stream reader producer cursor.val budget.val batch reader' := by
        refine ⟨hstop', rfl, ?_, ?_, ?_, ?_, by simp [batch, work], ⟨rfl, rfl, rfl⟩⟩
        · change (update stop).val = reader.cursors.val.set producer.val stop
          rw [hpos, Vec.set_val_eq]
        · exact ⟨by simpa only [batch, hstop'] using hentries, by simpa only [reader', hstop'] using hseen,
            by simpa only [batch, work, hstop'] using hchecks⟩
        · simpa [batch, work] using hrp
        · simpa [batch, work] using hlp
      split
      · rename_i heq
        rw [WP.spec_ok]
        exact .complete hout ((congrArg (fun x : Usize => x.val) heq).trans hsize')
      · rename_i hne
        rw [WP.spec_ok]
        have hd : stop.val ≠ size.val := fun e => hne (UScalar.eq_of_val_eq e)
        have hlt : stop.val < frontier stream := by omega
        exact .more hout hlt

theorem BatchAt.probe_count {catalog : List U32} {stream : Stream} {reader reader' : Reader}
    {producer : Usize} {cursor budget : Nat} {batch : Batch}
    (h : BatchAt catalog stream reader producer cursor budget batch reader') :
    batch.work.retained_probes.val + batch.work.live_probes.val = min budget (frontier stream - cursor) := by
  rw [h.retained, h.live, h.next]
  unfold retainedCount liveCount endCursor
  omega

structure ReaderOK (facts producers : Nat) (reader : Reader) : Prop where
  cursors : reader.cursors.val.length = producers
  seen : reader.seen.val.length = facts

structure StoreOK (s : producer_streams.Store) : Prop where
  streams : ∀ i (hi : i < s.streams.val.length), StreamOK s.catalog.val s.streams.val[i]
  readers : ∀ i (hi : i < s.readers.val.length),
    ReaderOK s.catalog.val.length s.streams.val.length s.readers.val[i]

/-- One address selects exactly one producer and one subscriber. Bad public
addresses return their own error before either state is changed. -/
def StoreReadAt (s : producer_streams.Store) (reader producer cursor budget : Usize)
    (result : core.result.Result Prefix StreamError) (s' : producer_streams.Store) : Prop :=
  if hp : producer.val < s.streams.val.length then
    if hr : reader.val < s.readers.val.length then
      ∃ out, PrefixAt s.catalog.val s.streams.val[producer.val] s.readers.val[reader.val]
        producer cursor budget result out ∧ s' = {s with readers := s.readers.set reader out}
    else result = .Err .InvalidReader ∧ s' = s
  else result = .Err .InvalidProducer ∧ s' = s

theorem store_read_spec (s : producer_streams.Store) (reader producer cursor budget : Usize) (h : StoreOK s) :
    producer_streams.Store.read s reader producer cursor budget ⦃ result s' =>
      StoreReadAt s reader producer cursor budget result s' ⦄ := by
  unfold producer_streams.Store.read
  dsimp only
  split
  · rename_i hp
    have hbad : ¬ producer.val < s.streams.val.length := by scalar_tac
    simp [WP.spec_ok, StoreReadAt, hbad]
  · rename_i hp
    have hprod : producer.val < s.streams.val.length := by scalar_tac
    split
    · rename_i hr
      have hbad : ¬ reader.val < s.readers.val.length := by scalar_tac
      simp [WP.spec_ok, StoreReadAt, hprod, hbad]
    · rename_i hr
      have hreader : reader.val < s.readers.val.length := by scalar_tac
      step with Vec.index_usize_spec s.streams producer hprod as ⟨stream, hstream⟩
      step with Vec.index_mut_usize_spec s.readers reader hreader as ⟨current, write, hreader', hwrite⟩
      have hstream' : StreamOK s.catalog.val stream := hstream.symm ▸ h.streams _ hprod
      have hcurrent : ReaderOK s.catalog.val.length s.streams.val.length current :=
        hreader'.symm ▸ h.readers _ hreader
      have hderef : s.catalog.deref.val = s.catalog.val := by simp [Vec.deref]
      step with read_prefix_spec s.catalog.deref stream current producer cursor budget (by rwa [hderef])
        (by simpa only [hcurrent.cursors] using hprod) (by rw [hderef]; exact hcurrent.seen)
        as ⟨result, out, hs⟩
      refine (show StoreReadAt s reader producer cursor budget result {s with readers := write out} from ?_)
      unfold StoreReadAt
      simp only [hprod, hreader, ↓reduceDIte]
      refine ⟨out, ?_, by rw [hwrite]⟩
      rwa [← hstream, ← hreader', ← hderef]

/-- Only the addressed stream is replaced by the exact retained summary.
Other producer states and every reader cursor remain identical. -/
def StoreReclaimAt (s : producer_streams.Store) (producer : Usize)
    (result : core.result.Result Unit StreamError) (s' : producer_streams.Store) : Prop :=
  if hp : producer.val < s.streams.val.length then
    ∃ out, result = .Ok () ∧ s' = {s with streams := s.streams.set producer out} ∧
      StreamOK s.catalog.val out ∧ history s.catalog.val out = history s.catalog.val s.streams.val[producer.val]
  else result = .Err .InvalidProducer ∧ s' = s

theorem store_reclaim_spec (s : producer_streams.Store) (producer count : Usize) (h : StoreOK s) :
    producer_streams.Store.reclaim s producer count ⦃ result s' =>
      StoreReclaimAt s producer result s' ⦄ := by
  unfold producer_streams.Store.reclaim
  dsimp only
  split
  · rename_i hp
    have hbad : ¬ producer.val < s.streams.val.length := by scalar_tac
    simp [WP.spec_ok, StoreReclaimAt, hbad]
  · rename_i hp
    have hprod : producer.val < s.streams.val.length := by scalar_tac
    step with Vec.index_mut_usize_spec s.streams producer hprod as ⟨stream, write, hstream, hwrite⟩
    have hstream' : StreamOK s.catalog.val stream := hstream.symm ▸ h.streams _ hprod
    step with reclaim_history s.catalog.val stream count hstream' as ⟨out, hv, hh⟩
    unfold StoreReclaimAt
    simp only [hprod, ↓reduceDIte]
    exact ⟨out, trivial, by rw [hwrite], hv, by rwa [← hstream]⟩

def EntryAt {facts : Nat} (raw : Entry)
    (logical : RwLog.Optimized.ProducerStreams.Entry U32 facts) : Prop :=
  raw.id.val = logical.1.val ∧ raw.payload = logical.2

def SeenAt {facts : Nat} (raw : List Bool) (logical : Finset (Fin facts)) : Prop :=
  ∀ key, raw[key.val]?.getD false = true ↔ key ∈ logical

private theorem mark_seen {facts : Nat} {bits : List Bool} {prior : Finset (Fin facts)}
    (hwide : bits.length = facts) (hs : SeenAt bits prior) (key : Fin facts) :
    SeenAt (bits.set key.val true) (insert key prior) := by
  intro id
  by_cases h : id = key
  · subst id
    have hi : key.val < bits.length := hwide.symm ▸ key.isLt
    simp [List.getElem?_set_self hi]
  · have hn : key.val ≠ id.val := fun e => h (Fin.ext e.symm)
    rw [List.getElem?_set_ne hn, hs]
    simp [h]

/-- The native dense seen bits and the reference seen-ID set implement the
same ordered delivery and the same count of ID checks. -/
theorem consume_refines {facts : Nat} (restriction : Restriction)
    {bits : List Bool} {prior : Finset (Fin facts)} {raw : List Entry}
    {logical : List (RwLog.Optimized.ProducerStreams.Entry U32 facts)}
    (hwide : bits.length = facts) (hs : SeenAt bits prior) (he : List.Forall₂ EntryAt raw logical) :
    let native := consume restriction bits raw
    let model := RwLog.Optimized.ProducerStreams.consume (accepts restriction) prior logical
    native.seen.length = facts ∧ SeenAt native.seen model.seen ∧
      List.Forall₂ EntryAt native.entries model.entries ∧ native.idChecks = model.idChecks := by
  induction he generalizing bits prior with
  | nil => exact ⟨hwide, hs, .nil, rfl⟩
  | @cons entry logicalEntry rest logicalRest he htail ih =>
    have hid := he.1
    have hp := he.2
    cases hAccept : accepts restriction entry.payload
    · have hLogical : accepts restriction logicalEntry.2 = false := hp ▸ hAccept
      simpa only [consume, consumeOne, hAccept, hLogical, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, Nat.zero_add, RwLog.Optimized.ProducerStreams.consume] using ih hwide hs
    · have hLogical : accepts restriction logicalEntry.2 = true := hp ▸ hAccept
      by_cases hHad : logicalEntry.1 ∈ prior
      · have hBit : bits[entry.id.val]?.getD false = true := by rw [hid]; exact (hs _).2 hHad
        obtain ⟨hlen, hseen, hentries, hchecks⟩ := ih hwide hs
        simp only [consume, consumeOne, hAccept, hLogical, hBit, hHad, ↓reduceIte, List.nil_append,
          RwLog.Optimized.ProducerStreams.consume]
        exact ⟨hlen, hseen, hentries, by omega⟩
      · have hBit : bits[entry.id.val]?.getD false = false := by
          rw [hid]
          exact Bool.eq_false_iff.mpr (fun ht => hHad ((hs _).1 ht))
        have hBitLogical : bits[logicalEntry.1.val]?.getD false = false := by simpa only [hid] using hBit
        have hmarked := mark_seen hwide hs logicalEntry.1
        have hlen : (bits.set logicalEntry.1.val true).length = facts := by simpa using hwide
        obtain ⟨hlen', hseen, hentries, hchecks⟩ := ih hlen hmarked
        simp only [consume, consumeOne, hAccept, hLogical, hid, hBitLogical, hHad, Bool.false_eq_true, ↓reduceIte,
          List.singleton_append, RwLog.Optimized.ProducerStreams.consume]
        exact ⟨hlen', hseen, .cons he hentries, by omega⟩

/-- A native batch refines the reference delivery on the same selected
logical entries. This transfers its exact coverage and duplicate-ID law. -/
theorem BatchAt.delivery_refines {facts : Nat} {catalog : List U32} {stream : Stream}
    {reader reader' : Reader} {producer : Usize} {cursor budget : Nat} {batch : Batch}
    {prior : Finset (Fin facts)} {logical : List (RwLog.Optimized.ProducerStreams.Entry U32 facts)}
    (h : BatchAt catalog stream reader producer cursor budget batch reader')
    (hwide : reader.seen.val.length = facts) (hs : SeenAt reader.seen.val prior)
    (he : List.Forall₂ EntryAt
      (window (history catalog stream) cursor (endCursor stream cursor budget)) logical) :
    let expected := RwLog.Optimized.ProducerStreams.consume (accepts reader.restriction) prior logical
    SeenAt reader'.seen.val expected.seen ∧ List.Forall₂ EntryAt batch.entries.val expected.entries ∧
      batch.work.id_checks.val = expected.idChecks := by
  obtain ⟨hentries, hseen, hchecks⟩ := h.delivery
  rw [hentries, hseen, hchecks]
  exact (consume_refines reader.restriction hwide hs he).2

private theorem window_budget (catalog : List U32) (stream : Stream) (cursor budget : Nat) :
    window (history catalog stream) cursor (endCursor stream cursor budget) =
      ((history catalog stream).drop cursor).take budget := by
  simp only [window, endCursor, Nat.add_sub_cancel_left]
  by_cases h : budget ≤ frontier stream - cursor
  · rw [Nat.min_eq_left h]
  · have hl : ((history catalog stream).drop cursor).length = frontier stream - cursor := by simp
    rw [Nat.min_eq_right (by omega), ← hl, List.take_length, List.take_of_length_le (by omega)]

open RwLog.Optimized.ProducerStreams in
/-- Agreement of the complete logical histories implies agreement of the
selected reference stream slice, including partially scanned checkpoints. -/
theorem BatchAt.reference_history {facts : Nat} {catalog : List U32} {stream : Stream}
    {reader reader' : Reader} {producer : Usize} {cursor budget : Nat} {batch : Batch}
    {prior : Finset (Fin facts)} (modelCatalog : Vector U32 facts)
    (modelStream : RwLog.Optimized.ProducerStreams.Stream U32 facts)
    (h : BatchAt catalog stream reader producer cursor budget batch reader')
    (hwide : reader.seen.val.length = facts) (hs : SeenAt reader.seen.val prior)
    (he : List.Forall₂ EntryAt (history catalog stream) (modelStream.history modelCatalog).toList) :
    let logical := ((modelStream.slice cursor budget).entries modelCatalog).toList
    let expected := RwLog.Optimized.ProducerStreams.consume (accepts reader.restriction) prior logical
    SeenAt reader'.seen.val expected.seen ∧ List.Forall₂ EntryAt batch.entries.val expected.entries ∧
      batch.work.id_checks.val = expected.idChecks := by
  apply BatchAt.delivery_refines h hwide hs
  rw [window_budget, RwLog.Optimized.ProducerStreams.Stream.slice_exact, Array.toList_extract,
    List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  exact List.forall₂_take _ (List.forall₂_drop _ he)

end RwLogVerified.ProducerStreams
