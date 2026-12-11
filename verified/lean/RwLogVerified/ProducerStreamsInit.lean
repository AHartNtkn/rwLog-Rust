import RwLogVerified.ProducerStreams

/-!
# Constructing and growing the native producer store

The public Rust constructor establishes the replay invariant. Subscribing
adds an independent reader and publishing appends a single catalog entry to
one producer without changing any existing position.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.ProducerStreams

open producer_streams (Entry Reader Restriction Stream StreamError)

/-- The native cap reserves sixteen machine words of address space per slot. -/
def maxSlots : Nat := core.num.Isize.MAX.val.toNat / (16 * (System.Platform.numBits / 8))

private theorem word_bytes_spec : producer_streams.WORD_BYTES ⦃ bytes =>
    bytes.val = System.Platform.numBits / 8 ⦄ := by
  unfold producer_streams.WORD_BYTES
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Usize.BITS, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq,
        UScalar.max_USize_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  step with Usize.div_spec bits (y := 8#usize) (by decide) as ⟨bytes, hbytes⟩
  simpa only [hcast, UScalarTy.Usize_numBits_eq] using hbytes

theorem max_slots_spec : producer_streams.MAX_SLOTS ⦃ limit => limit.val = maxSlots ⦄ := by
  unfold producer_streams.MAX_SLOTS
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hmax⟩
  step with word_bytes_spec as ⟨bytes, hbytes⟩
  have hm : (16#usize : Usize).val * bytes.val ≤ Usize.max := by
    rw [hbytes]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with Usize.mul_spec (x := 16#usize) (y := bytes) hm as ⟨size, hsize⟩
  have hv : size.val = 16 * (System.Platform.numBits / 8) := by scalar_tac
  have hnz : size.val ≠ 0 := by rw [hv]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := size) hnz as ⟨limit, hlimit⟩
  have hmax' : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hmax
  rw [hlimit, hmax', hv, maxSlots]

private def fillBody {α : Type} (size : Usize) (value : α) (v : Vec α) :
    Result (ControlFlow (Vec α) (Vec α)) := do
  if v.len < size then
    let out ← v.push value
    ok (cont out)
  else ok (done v)

private theorem fill_spec {α : Type} (size : Usize) (value : α) :
    loop (fillBody size value) (Vec.new α) ⦃ out => out.val = List.replicate size.val value ⦄ := by
  apply loop.spec_decr_nat (fun v : Vec α => size.val - v.val.length)
    (fun v => v.val.length ≤ size.val ∧ v.val = List.replicate v.val.length value)
  · intro v ⟨hlen, hv⟩
    unfold fillBody
    split
    · rename_i hlt
      have hinside : v.val.length < size.val := by
        have hlt' : v.len.val < size.val := hlt
        rwa [Vec.len_val] at hlt'
      have hmax := size.hrBounds
      rw [UScalar.rMax_eq_max, UScalar.max_USize_eq] at hmax
      have hspace : v.val.length < Usize.max := by omega
      step with Vec.push_spec v value hspace as ⟨out, ho⟩
      have he : out.val.length = v.val.length + 1 := by simp [ho]
      refine ⟨by omega, ?_, by omega⟩
      rw [he, List.replicate_succ', ← hv, ho]
    · rename_i hge
      have houtside : ¬ v.val.length < size.val := by
        have hge' : ¬ v.len.val < size.val := hge
        rwa [Vec.len_val] at hge'
      have he : v.val.length = size.val := by omega
      rw [WP.spec_ok]
      exact hv.trans (congrArg (fun n => List.replicate n value) he)
  · simp

def emptyStream : Stream := ⟨Vec.new Usize, Vec.new Entry⟩

theorem empty_stream_ok (catalog : List U32) : StreamOK catalog emptyStream := by
  constructor <;> simp [emptyStream, frontier]

private theorem new_loop_spec (count : Usize) :
    producer_streams.Store.new_loop count (Vec.new Stream) ⦃ streams =>
      streams.val = List.replicate count.val emptyStream ⦄ :=
  fill_spec count emptyStream

def HasCapacity (catalog : Vec U32) (producers streamCap readerCap : Usize) : Prop :=
  catalog.val.length ≤ maxSlots ∧ producers.val ≤ maxSlots ∧
    streamCap.val ≤ maxSlots ∧ readerCap.val ≤ maxSlots

def NewAt (catalog : Vec U32) (producers streamCap readerCap : Usize) :
    core.result.Result producer_streams.Store StreamError → Prop
  | .Ok s => HasCapacity catalog producers streamCap readerCap ∧ StoreOK s ∧
      s.catalog = catalog ∧ s.streams.val = List.replicate producers.val emptyStream ∧
      s.readers.val = [] ∧ s.stream_capacity = streamCap ∧ s.reader_capacity = readerCap
  | .Err error => error = .CapacityLimit ∧ ¬ HasCapacity catalog producers streamCap readerCap

/-- Construction initializes exactly the requested stream slots and owns
the original immutable catalog. -/
theorem store_new_spec (catalog : Vec U32) (producers streamCap readerCap : Usize) :
    producer_streams.Store.new catalog producers streamCap readerCap ⦃ out =>
      NewAt catalog producers streamCap readerCap out ⦄ := by
  unfold producer_streams.Store.new
  step with max_slots_spec as ⟨limit, hlimit⟩
  split
  · rename_i hbad
    rw [WP.spec_ok]
    refine ⟨rfl, fun h => ?_⟩
    have := h.1
    scalar_tac
  · rename_i hcatalog
    split
    · rename_i hbad
      rw [WP.spec_ok]
      refine ⟨rfl, fun h => ?_⟩
      have := h.2.1
      scalar_tac
    · rename_i hproducers
      split
      · rename_i hbad
        rw [WP.spec_ok]
        refine ⟨rfl, fun h => ?_⟩
        have := h.2.2.1
        scalar_tac
      · rename_i hstream
        split
        · rename_i hbad
          rw [WP.spec_ok]
          refine ⟨rfl, fun h => ?_⟩
          have := h.2.2.2
          scalar_tac
        · rename_i hreader
          step with new_loop_spec producers as ⟨streams, he⟩
          refine ⟨⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩,
            ⟨?_, ?_⟩, rfl, he, rfl, rfl, rfl⟩
          · intro i hi
            have hmem : streams.val[i] ∈ List.replicate producers.val emptyStream := by
              rw [← he]
              exact List.getElem_mem hi
            rw [(List.mem_replicate.1 hmem).2]
            exact empty_stream_ok _
          · intro i hi
            simp at hi

private theorem cursors_loop_spec (streams : Vec Stream) :
    producer_streams.Store.subscribe_loop0 streams (Vec.new Usize) ⦃ cursors =>
      cursors.val = List.replicate streams.val.length (0#usize) ⦄ := by
  change loop (fillBody streams.len (0#usize)) (Vec.new Usize) ⦃ cursors =>
    cursors.val = List.replicate streams.length (0#usize) ⦄
  simpa only [Vec.len_val] using fill_spec streams.len (0#usize)

private theorem seen_loop_spec (catalog : Vec U32) :
    producer_streams.Store.subscribe_loop1 catalog (Vec.new Bool) ⦃ seen =>
      seen.val = List.replicate catalog.val.length false ⦄ := by
  change loop (fillBody catalog.len false) (Vec.new Bool) ⦃ seen =>
    seen.val = List.replicate catalog.length false ⦄
  simpa only [Vec.len_val] using fill_spec catalog.len false

private theorem reader_ok_of_mem {s : producer_streams.Store} (h : StoreOK s) {r : Reader}
    (hr : r ∈ s.readers.val) : ReaderOK s.catalog.val.length s.streams.val.length r := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hr
  exact he ▸ h.readers i hi

private theorem store_ok_append_reader {s : producer_streams.Store} (h : StoreOK s)
    (readers : Vec Reader) (r : Reader) (hr : readers.val = s.readers.val ++ [r])
    (hok : ReaderOK s.catalog.val.length s.streams.val.length r) :
    StoreOK {s with readers} := by
  refine ⟨h.streams, ?_⟩
  intro i hi
  let elem := readers.val[i]'hi
  have hm : elem ∈ readers.val := List.getElem_mem hi
  change ReaderOK s.catalog.val.length s.streams.val.length elem
  rw [hr, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hm
  · exact reader_ok_of_mem h hm
  · exact hm.symm ▸ hok

def SubscribeAt (s : producer_streams.Store) (restriction : Restriction)
    (result : core.result.Result Usize StreamError) (s' : producer_streams.Store) : Prop :=
  match result with
  | .Err e => e = .CapacityLimit ∧ s.reader_capacity.val ≤ s.readers.val.length ∧ s' = s
  | .Ok id => ∃ (cursors : Vec Usize) (seen : Vec Bool) (readers : Vec Reader),
      s.readers.val.length < s.reader_capacity.val ∧ id.val = s.readers.val.length ∧
      cursors.val = List.replicate s.streams.val.length (0#usize) ∧
      seen.val = List.replicate s.catalog.val.length false ∧
      readers.val = s.readers.val ++ [⟨restriction, cursors, seen⟩] ∧
      s' = {s with readers} ∧ StoreOK s'

/-- A subscription installs a fresh reader at zero on every producer, with
empty seen bits independent of earlier readers. -/
theorem store_subscribe_spec (s : producer_streams.Store) (restriction : Restriction) (h : StoreOK s) :
    producer_streams.Store.subscribe s restriction ⦃ result s' =>
      SubscribeAt s restriction result s' ⦄ := by
  unfold producer_streams.Store.subscribe
  dsimp only
  split
  · rename_i hcap
    rw [WP.spec_ok]
    exact ⟨rfl, by scalar_tac, rfl⟩
  · rename_i hcap
    have hroom : s.readers.val.length < s.reader_capacity.val := by scalar_tac
    have hmax : s.readers.val.length < Usize.max := by scalar_tac
    step with cursors_loop_spec s.streams as ⟨cursors, hcursor⟩
    step with seen_loop_spec s.catalog as ⟨seen, hseen⟩
    let reader : Reader := ⟨restriction, cursors, seen⟩
    step with Vec.push_spec s.readers reader hmax as ⟨readers, hout⟩
    have hreader : ReaderOK s.catalog.val.length s.streams.val.length reader :=
      ⟨by simp [reader, hcursor], by simp [reader, hseen]⟩
    exact ⟨cursors, seen, readers, hroom, Vec.len_val _, hcursor, hseen, hout, rfl,
      store_ok_append_reader h readers reader hout hreader⟩

theorem StoreOK.set_stream {s : producer_streams.Store} (h : StoreOK s)
    (producer : Usize) (stream : Stream) (hs : StreamOK s.catalog.val stream) :
    StoreOK {s with streams := s.streams.set producer stream} := by
  constructor
  · intro i hi
    have hi' : i < s.streams.val.length := by simpa [Vec.set_val_eq] using hi
    change StreamOK s.catalog.val (s.streams.set producer stream).val[i]
    simp only [Vec.set_val_eq, List.getElem_set]
    split
    · exact hs
    · exact h.streams i hi'
  · intro i hi
    change ReaderOK s.catalog.val.length (s.streams.set producer stream).val.length s.readers.val[i]
    simpa only [Vec.set_val_eq, List.length_set] using h.readers i hi

theorem StoreOK.set_reader {s : producer_streams.Store} (h : StoreOK s)
    (subscriber : Usize) (reader : Reader) (hr : ReaderOK s.catalog.val.length s.streams.val.length reader) :
    StoreOK {s with readers := s.readers.set subscriber reader} := by
  refine ⟨h.streams, ?_⟩
  intro i hi
  have hi' : i < s.readers.val.length := by simpa [Vec.set_val_eq] using hi
  change ReaderOK s.catalog.val.length s.streams.val.length (s.readers.set subscriber reader).val[i]
  simp only [Vec.set_val_eq, List.getElem_set]
  split
  · exact hr
  · exact h.readers i hi'

def PublishAt (s : producer_streams.Store) (producer id : Usize)
    (result : core.result.Result Unit StreamError) (s' : producer_streams.Store) : Prop :=
  if hp : producer.val < s.streams.val.length then
    if id.val < s.catalog.val.length then
      let stream := s.streams.val[producer.val]
      if frontier stream < s.stream_capacity.val then
        ∃ out, result = .Ok () ∧ s' = {s with streams := s.streams.set producer out} ∧
          out.retained = stream.retained ∧ out.live.val = stream.live.val ++ [resolve s.catalog.val id] ∧
          history s.catalog.val out = history s.catalog.val stream ++ [resolve s.catalog.val id] ∧
          StoreOK s'
      else result = .Err .CapacityLimit ∧ s' = s
    else result = .Err .InvalidFactId ∧ s' = s
  else result = .Err .InvalidProducer ∧ s' = s

private theorem stream_ok_append_live (catalog : List U32) (stream : Stream) (live : Vec Entry)
    (id : Usize) (h : StreamOK catalog stream) (hid : id.val < catalog.length)
    (hlive : live.val = stream.live.val ++ [resolve catalog id]) (hroom : frontier stream < Usize.max) :
    StreamOK catalog {stream with live} := by
  refine ⟨h.retained, ?_, ?_, ?_⟩
  · intro entry he
    change entry ∈ live.val at he
    rw [hlive, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h.live _ he
    · exact hid
  · intro entry he
    change entry ∈ live.val at he
    rw [hlive, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h.payload _ he
    · rfl
  · change stream.retained.val.length + live.val.length ≤ Usize.max
    rw [hlive, List.length_append, List.length_singleton]
    unfold frontier at hroom
    omega

/-- Publication keeps the previous history as an exact prefix. Invalid
producer, invalid catalog ID, and exhaustion return separate errors and
preserve the entire store. -/
theorem store_publish_spec (s : producer_streams.Store) (producer id : Usize) (h : StoreOK s) :
    producer_streams.Store.publish s producer id ⦃ result s' =>
      PublishAt s producer id result s' ⦄ := by
  unfold producer_streams.Store.publish
  dsimp only
  split
  · rename_i hp
    have hbad : ¬ producer.val < s.streams.val.length := by scalar_tac
    simp [WP.spec_ok, PublishAt, hbad]
  · rename_i hp
    have hprod : producer.val < s.streams.val.length := by scalar_tac
    split
    · rename_i hid
      have hbad : ¬ id.val < s.catalog.val.length := by scalar_tac
      simp [WP.spec_ok, PublishAt, hprod, hbad]
    · rename_i hid
      have hid' : id.val < s.catalog.val.length := by scalar_tac
      step with Vec.index_mut_usize_spec s.streams producer hprod as ⟨stream, write, hstream, hwrite⟩
      have hvalid : StreamOK s.catalog.val stream := hstream.symm ▸ h.streams _ hprod
      have hroom : stream.retained.len.val + stream.live.len.val ≤ Usize.max := by
        simpa [frontier] using hvalid.bounded
      step with Usize.add_spec (x := stream.retained.len) (y := stream.live.len) hroom as ⟨size, hsize⟩
      have hlen : size.val = frontier stream := by simpa only [Vec.len_val, frontier] using hsize
      split
      · rename_i hcap
        have hfull : ¬ frontier stream < s.stream_capacity.val := by rw [← hlen]; scalar_tac
        have hw : write stream = s.streams := by
          apply Vec.ext
          rw [hwrite, Vec.set_val_eq, hstream, List.set_getElem_self hprod]
        rw [WP.spec_ok]
        simp [PublishAt, hprod, hid', ← hstream, hfull, hw]
      · rename_i hcap
        have hspace : frontier stream < s.stream_capacity.val := by rw [← hlen]; scalar_tac
        have hmax : frontier stream < Usize.max := by scalar_tac
        have hcanPush : stream.live.val.length < Usize.max := by unfold frontier at hmax; omega
        step with Vec.index_usize_spec s.catalog id hid' as ⟨payload, hvalue⟩
        have hresolve : (⟨id, payload⟩ : Entry) = resolve s.catalog.val id := by
          simp [resolve, List.getElem?_eq_getElem hid', hvalue]
        step with Vec.push_spec stream.live (⟨id, payload⟩ : Entry) hcanPush as ⟨live, hlive⟩
        rw [hresolve] at hlive
        let out : Stream := {stream with live}
        have hout : StreamOK s.catalog.val out := stream_ok_append_live _ _ _ _ hvalid hid' hlive hmax
        have hh : history s.catalog.val out = history s.catalog.val stream ++ [resolve s.catalog.val id] := by
          simp only [history, out, hlive, List.append_assoc]
        unfold PublishAt
        simp only [hprod, hid', ↓reduceDIte, ↓reduceIte, ← hstream, hspace]
        refine ⟨out, trivial, by rw [hwrite], rfl, hlive, hh, ?_⟩
        rw [hwrite]
        exact h.set_stream producer out hout

private theorem consume_seen_length (restriction : Restriction) (seen : List Bool) (entries : List Entry) :
    (consume restriction seen entries).seen.length = seen.length := by
  induction entries generalizing seen with
  | nil => rfl
  | cons entry more ih =>
    have hhead : (consumeOne restriction seen entry).seen.length = seen.length := by
      unfold consumeOne
      split
      · split <;> simp
      · rfl
    exact (ih (consumeOne restriction seen entry).seen).trans hhead

theorem BatchAt.preserves_reader {catalog : List U32} {stream : Stream} {reader reader' : Reader}
    {producer : Usize} {cursor budget facts producers : Nat} {batch : producer_streams.Batch}
    (h : BatchAt catalog stream reader producer cursor budget batch reader')
    (hvalid : ReaderOK facts producers reader) : ReaderOK facts producers reader' := by
  refine ⟨?_, ?_⟩
  · rw [h.positions, List.length_set, hvalid.cursors]
  · rw [h.delivery.2.1, consume_seen_length, hvalid.seen]

theorem PrefixAt.preserves_reader {catalog : List U32} {stream : Stream} {reader reader' : Reader}
    {producer cursor budget : Usize} {facts producers : Nat}
    {result : core.result.Result producer_streams.Prefix StreamError}
    (h : PrefixAt catalog stream reader producer cursor budget result reader')
    (hvalid : ReaderOK facts producers reader) : ReaderOK facts producers reader' := by
  cases h with
  | invalid _ => exact hvalid
  | complete h _ => exact h.preserves_reader hvalid
  | more h _ => exact h.preserves_reader hvalid

theorem StoreReadAt.preserves {s s' : producer_streams.Store} {reader producer cursor budget : Usize}
    {result : core.result.Result producer_streams.Prefix StreamError}
    (h : StoreReadAt s reader producer cursor budget result s') (hok : StoreOK s) : StoreOK s' := by
  unfold StoreReadAt at h
  split at h
  · split at h
    · rename_i hi
      obtain ⟨out, hpost, rfl⟩ := h
      exact hok.set_reader reader out (hpost.preserves_reader (hok.readers reader.val hi))
    · rw [h.2]
      exact hok
  · rw [h.2]
    exact hok

theorem StoreReclaimAt.preserves {s s' : producer_streams.Store} {producer : Usize}
    {result : core.result.Result Unit StreamError}
    (h : StoreReclaimAt s producer result s') (hok : StoreOK s) : StoreOK s' := by
  unfold StoreReclaimAt at h
  split at h
  · obtain ⟨out, _, rfl, hout, _⟩ := h
    exact hok.set_stream producer out hout
  · rw [h.2]
    exact hok

theorem SubscribeAt.preserves {s s' : producer_streams.Store} {restriction : Restriction}
    {result : core.result.Result Usize StreamError}
    (h : SubscribeAt s restriction result s') (hok : StoreOK s) : StoreOK s' := by
  cases result with
  | Err _ => rw [h.2.2]; exact hok
  | Ok _ => obtain ⟨_, _, _, _, _, _, _, _, _, hout⟩ := h; exact hout

theorem PublishAt.preserves {s s' : producer_streams.Store} {producer id : Usize}
    {result : core.result.Result Unit StreamError}
    (h : PublishAt s producer id result s') (hok : StoreOK s) : StoreOK s' := by
  unfold PublishAt at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · obtain ⟨_, _, _, _, _, _, hout⟩ := h
        exact hout
      · rw [h.2]; exact hok
    · rw [h.2]; exact hok
  · rw [h.2]; exact hok

theorem store_read_preserves (s : producer_streams.Store) (reader producer cursor budget : Usize)
    (h : StoreOK s) : producer_streams.Store.read s reader producer cursor budget ⦃ result s' =>
      StoreReadAt s reader producer cursor budget result s' ∧ StoreOK s' ⦄ := by
  step with store_read_spec s reader producer cursor budget h as ⟨result, out, hpost⟩
  exact ⟨hpost, hpost.preserves h⟩

theorem store_reclaim_preserves (s : producer_streams.Store) (producer count : Usize)
    (h : StoreOK s) : producer_streams.Store.reclaim s producer count ⦃ result s' =>
      StoreReclaimAt s producer result s' ∧ StoreOK s' ⦄ := by
  step with store_reclaim_spec s producer count h as ⟨result, out, hpost⟩
  exact ⟨hpost, hpost.preserves h⟩

theorem store_subscribe_preserves (s : producer_streams.Store) (restriction : Restriction)
    (h : StoreOK s) : producer_streams.Store.subscribe s restriction ⦃ result s' =>
      SubscribeAt s restriction result s' ∧ StoreOK s' ⦄ := by
  step with store_subscribe_spec s restriction h as ⟨result, out, hpost⟩
  exact ⟨hpost, hpost.preserves h⟩

theorem store_publish_preserves (s : producer_streams.Store) (producer id : Usize)
    (h : StoreOK s) : producer_streams.Store.publish s producer id ⦃ result s' =>
      PublishAt s producer id result s' ∧ StoreOK s' ⦄ := by
  step with store_publish_spec s producer id h as ⟨result, out, hpost⟩
  exact ⟨hpost, hpost.preserves h⟩

end RwLogVerified.ProducerStreams
