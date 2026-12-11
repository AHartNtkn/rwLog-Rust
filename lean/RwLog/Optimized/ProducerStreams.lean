import Init.Data.Array.Extract
import Mathlib.Data.Finset.Basic

/-!
# Producer-specific replay for exact facts

Fact IDs index an immutable finite catalog. Each producer has its own ordered
positions. A retained prefix stores only IDs, while the live suffix carries
the published payloads. Replay reconstructs retained payloads by catalog
lookup and advances only the selected producer's position. A subscriber's
restriction and seen IDs apply to one consumption obligation.
-/

namespace RwLog.Optimized.ProducerStreams

abbrev FactId (facts : Nat) := Fin facts
abbrev Entry (Fact : Type) (facts : Nat) := FactId facts × Fact

variable {Fact : Type} {facts producers : Nat}

def resolve (catalog : Vector Fact facts) (id : FactId facts) : Entry Fact facts :=
  (id, catalog[id.val])

@[simp] theorem resolve_id (catalog : Vector Fact facts) (id : FactId facts) :
    (resolve catalog id).1 = id := rfl

structure Stream (Fact : Type) (facts : Nat) where
  retained : Array (FactId facts)
  live : Array (Entry Fact facts)

namespace Stream

def empty : Stream Fact facts := ⟨#[], #[]⟩

def length (s : Stream Fact facts) : Nat := s.retained.size + s.live.size

/-- The full sequence is a specification. The reader only decodes the
portion of the retained prefix requested at its current cursor. -/
def history (s : Stream Fact facts) (catalog : Vector Fact facts) : Array (Entry Fact facts) :=
  s.retained.map (resolve catalog) ++ s.live

@[simp] theorem history_size (s : Stream Fact facts) (catalog : Vector Fact facts) :
    (s.history catalog).size = s.length := by simp [history, length]

/-- Live copies of a fact carry precisely the payload at its immutable ID. -/
def Valid (s : Stream Fact facts) (catalog : Vector Fact facts) : Prop :=
  ∀ entry ∈ s.live, resolve catalog entry.1 = entry

theorem valid_empty (catalog : Vector Fact facts) : (empty : Stream Fact facts).Valid catalog := by
  simp [Valid, empty]

def publish (s : Stream Fact facts) (catalog : Vector Fact facts) (id : FactId facts) : Stream Fact facts :=
  { s with live := s.live.push (resolve catalog id) }

theorem publish_valid {s : Stream Fact facts} {catalog : Vector Fact facts}
    (h : s.Valid catalog) (id : FactId facts) : (s.publish catalog id).Valid catalog := by
  intro entry he
  simp only [publish, Array.mem_push] at he
  rcases he with old | rfl
  · exact h entry old
  · rfl

theorem history_publish (s : Stream Fact facts) (catalog : Vector Fact facts) (id : FactId facts) :
    (s.publish catalog id).history catalog = (s.history catalog).push (resolve catalog id) := by
  simp [publish, history]

/-- Drop payload copies from the live prefix, retaining the same IDs at the
same absolute producer positions. Requests past the end reclaim all live entries. -/
def reclaim (s : Stream Fact facts) (count : Nat) : Stream Fact facts where
  retained := s.retained ++ (s.live.extract 0 count).map Prod.fst
  live := s.live.extract count s.live.size

theorem reclaim_valid {s : Stream Fact facts} {catalog : Vector Fact facts}
    (h : s.Valid catalog) (count : Nat) : (s.reclaim count).Valid catalog := by
  intro entry he
  obtain ⟨i, hi, eq⟩ := Array.getElem_of_mem he
  apply h entry
  change i < (s.live.extract count s.live.size).size at hi
  change (s.live.extract count s.live.size)[i] = entry at eq
  rw [Array.getElem_extract] at eq
  exact eq ▸ Array.getElem_mem (Array.getElem_extract_aux hi)

theorem history_reclaim {s : Stream Fact facts} {catalog : Vector Fact facts}
    (h : s.Valid catalog) (count : Nat) : (s.reclaim count).history catalog = s.history catalog := by
  have hrestore : ((s.live.extract 0 count).map Prod.fst).map (resolve catalog) =
      s.live.extract 0 count := by
    apply Array.ext
    · simp
    · intro i hi₁ hi₂
      simp only [Array.getElem_map]
      apply h
      rw [Array.getElem_extract]
      exact Array.getElem_mem (Array.getElem_extract_aux hi₂)
  simp only [history, reclaim, Array.map_append, hrestore, Array.append_assoc]
  rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _)]
  rw [show s.live.extract 0 (max count s.live.size) = s.live from by simp]

theorem history_resolves {s : Stream Fact facts} {catalog : Vector Fact facts}
    (h : s.Valid catalog) {entry : Entry Fact facts} (he : entry ∈ s.history catalog) :
    resolve catalog entry.1 = entry := by
  simp only [history, Array.mem_append, Array.mem_map] at he
  rcases he with ⟨id, _, rfl⟩ | hd
  · rfl
  · exact h entry hd

structure Slice (Fact : Type) (facts : Nat) where
  retained : Array (FactId facts)
  live : Array (Entry Fact facts)

def Slice.entries (s : Slice Fact facts) (catalog : Vector Fact facts) : Array (Entry Fact facts) :=
  s.retained.map (resolve catalog) ++ s.live

/-- Slice the two parts by direct array coordinates. The budget limits
candidate probes, even when the restriction rejects all candidates. -/
def slice (s : Stream Fact facts) (cursor budget : Nat) : Slice Fact facts where
  retained := s.retained.extract cursor (cursor + budget)
  live := s.live.extract (cursor - s.retained.size) (cursor + budget - s.retained.size)

theorem slice_exact (s : Stream Fact facts) (catalog : Vector Fact facts) (cursor budget : Nat) :
    (s.slice cursor budget).entries catalog = (s.history catalog).extract cursor (cursor + budget) := by
  simp [slice, Slice.entries, history, Array.extract_append]

end Stream

/-- The catalog is fixed throughout publication, reclamation, and reading. -/
structure Store (Fact : Type) (facts producers : Nat) where
  catalog : Vector Fact facts
  streams : Vector (Stream Fact facts) producers

namespace Store

def empty (catalog : Vector Fact facts) : Store Fact facts producers :=
  ⟨catalog, Vector.replicate producers Stream.empty⟩

def stream (s : Store Fact facts producers) (producer : Fin producers) : Stream Fact facts :=
  s.streams[producer.val]

def Valid (s : Store Fact facts producers) : Prop :=
  ∀ p : Fin producers, (s.stream p).Valid s.catalog

theorem valid_empty (catalog : Vector Fact facts) : (empty (producers := producers) catalog).Valid := by
  intro p
  simp [empty, stream, Stream.valid_empty]

def publish (s : Store Fact facts producers) (p : Fin producers) (id : FactId facts) :
    Store Fact facts producers :=
  {s with streams := s.streams.set p.val ((s.stream p).publish s.catalog id)}

def reclaim (s : Store Fact facts producers) (p : Fin producers) (count : Nat) :
    Store Fact facts producers :=
  {s with streams := s.streams.set p.val ((s.stream p).reclaim count)}

theorem stream_publish_other (s : Store Fact facts producers) {p q : Fin producers} (hne : p ≠ q)
    (id : FactId facts) : (s.publish q id).stream p = s.stream p := by
  have hn : p.val ≠ q.val := fun e => hne (Fin.ext e)
  simp [publish, stream, Ne.symm hn]

theorem stream_reclaim_other (s : Store Fact facts producers) {p q : Fin producers} (hne : p ≠ q)
    (count : Nat) : (s.reclaim q count).stream p = s.stream p := by
  have hn : p.val ≠ q.val := fun e => hne (Fin.ext e)
  simp [reclaim, stream, Ne.symm hn]

theorem valid_publish {s : Store Fact facts producers} (h : s.Valid) (p : Fin producers) (id : FactId facts) :
    (s.publish p id).Valid := by
  intro q
  by_cases he : q = p
  · subst q
    simpa [publish, stream] using Stream.publish_valid (h p) id
  · exact (s.stream_publish_other he id).symm ▸ h q

theorem valid_reclaim {s : Store Fact facts producers} (h : s.Valid) (p : Fin producers) (count : Nat) :
    (s.reclaim p count).Valid := by
  intro q
  by_cases he : q = p
  · subst q
    simpa [reclaim, stream] using Stream.reclaim_valid (h p) count
  · exact (s.stream_reclaim_other he count).symm ▸ h q

theorem history_reclaim {s : Store Fact facts producers} (h : s.Valid) (p q : Fin producers) (count : Nat) :
    ((s.reclaim p count).stream q).history (s.reclaim p count).catalog = (s.stream q).history s.catalog := by
  by_cases he : q = p
  · subst q
    simpa [reclaim, stream] using Stream.history_reclaim (h p) count
  · rw [s.stream_reclaim_other he count]
    rfl

theorem history_publish (s : Store Fact facts producers) (p : Fin producers) (id : FactId facts) :
    ((s.publish p id).stream p).history (s.publish p id).catalog =
      ((s.stream p).history s.catalog).push (resolve s.catalog id) := by
  simpa [publish, stream] using Stream.history_publish (s.stream p) s.catalog id

def publishMany (s : Store Fact facts producers) (p : Fin producers) : List (FactId facts) → Store Fact facts producers
  | [] => s
  | id :: more => (s.publish p id).publishMany p more

@[simp] theorem catalog_publishMany (s : Store Fact facts producers) (p : Fin producers)
    (ids : List (FactId facts)) : (s.publishMany p ids).catalog = s.catalog := by
  induction ids generalizing s with
  | nil => rfl
  | cons id ids ih => exact ih (s.publish p id)

theorem stream_publishMany_other (s : Store Fact facts producers) {p q : Fin producers} (hne : p ≠ q)
    (ids : List (FactId facts)) : (s.publishMany q ids).stream p = s.stream p := by
  induction ids generalizing s with
  | nil => rfl
  | cons id ids ih => exact (ih (s.publish q id)).trans (s.stream_publish_other hne id)

end Store

structure Delivery (Fact : Type) (facts : Nat) where
  entries : List (Entry Fact facts)
  seen : Finset (FactId facts)
  idChecks : Nat

def Eligible (accept : Fact → Bool) (entries : List (Entry Fact facts)) (id : FactId facts) : Prop :=
  ∃ entry ∈ entries, accept entry.2 = true ∧ entry.1 = id

private theorem eligible_cons (accept : Fact → Bool) (entry : Entry Fact facts)
    (entries : List (Entry Fact facts)) (id : FactId facts) :
    Eligible accept (entry :: entries) id ↔
      (accept entry.2 = true ∧ entry.1 = id) ∨ Eligible accept entries id := by
  constructor
  · rintro ⟨other, h, ha, hid⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl ⟨ha, hid⟩
    · exact Or.inr ⟨other, h, ha, hid⟩
  · rintro (⟨ha, hid⟩ | ⟨other, h, ha, hid⟩)
    · exact ⟨entry, List.mem_cons_self, ha, hid⟩
    · exact ⟨other, List.mem_cons_of_mem _ h, ha, hid⟩

/-- The first eligible occurrence delivers; later copies of the ID remain
producer supports and do not create another delivery for this subscriber. -/
def consume (accept : Fact → Bool) : Finset (FactId facts) → List (Entry Fact facts) → Delivery Fact facts
  | seen, [] => ⟨[], seen, 0⟩
  | seen, entry :: entries =>
    if accept entry.2 then
      if entry.1 ∈ seen then
        let rest := consume accept seen entries
        {rest with idChecks := rest.idChecks + 1}
      else
        let rest := consume accept (insert entry.1 seen) entries
        ⟨entry :: rest.entries, rest.seen, rest.idChecks + 1⟩
    else consume accept seen entries

structure DeliveryExact (accept : Fact → Bool) (prior : Finset (FactId facts))
    (entries : List (Entry Fact facts)) (out : Delivery Fact facts) : Prop where
  seen : ∀ id, id ∈ out.seen ↔ id ∈ prior ∨ Eligible accept entries id
  delivered : ∀ id, id ∈ out.entries.map Prod.fst ↔ id ∉ prior ∧ Eligible accept entries id
  unique : (out.entries.map Prod.fst).Nodup
  sound : ∀ entry ∈ out.entries, entry ∈ entries ∧ accept entry.2 = true
  idChecks : out.idChecks = (entries.filter fun e => accept e.2).length

theorem consume_exact (accept : Fact → Bool) (prior : Finset (FactId facts))
    (entries : List (Entry Fact facts)) : DeliveryExact accept prior entries (consume accept prior entries) := by
  induction entries generalizing prior with
  | nil =>
    refine ⟨?_, ?_, by simp [consume], ?_, rfl⟩
    · intro id; simp [consume, Eligible]
    · intro id; simp [consume, Eligible]
    · intro entry h; simp [consume] at h
  | cons entry entries ih =>
    cases ha : accept entry.2 with
    | false =>
      simp only [consume, ha, Bool.false_eq_true, ↓reduceIte]
      have h := ih prior
      refine ⟨?_, ?_, h.unique, ?_, ?_⟩
      · intro id; rw [h.seen, eligible_cons]; simp [ha]
      · intro id; rw [h.delivered, eligible_cons]; simp [ha]
      · intro e he
        obtain ⟨hm, hyes⟩ := h.sound e he
        exact ⟨List.mem_cons_of_mem _ hm, hyes⟩
      · simp [h.idChecks, ha]
    | true =>
      by_cases hs : entry.1 ∈ prior
      · simp only [consume, ha, ↓reduceIte, hs]
        have h := ih prior
        refine ⟨?_, ?_, h.unique, ?_, ?_⟩
        · intro id
          rw [h.seen, eligible_cons]
          simp only [ha, true_and]
          grind
        · intro id
          rw [h.delivered, eligible_cons]
          simp only [ha, true_and]
          grind
        · intro e he
          obtain ⟨hm, hyes⟩ := h.sound e he
          exact ⟨List.mem_cons_of_mem _ hm, hyes⟩
        · simp [h.idChecks, ha]
      · simp only [consume, ha, ↓reduceIte, hs]
        have h := ih (insert entry.1 prior)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro id
          rw [h.seen, eligible_cons, Finset.mem_insert]
          simp only [ha, true_and]
          grind
        · intro id
          simp only [List.map_cons, List.mem_cons, h.delivered, eligible_cons, Finset.mem_insert,
            ha, true_and]
          grind
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨fun hm => (h.delivered _).1 hm |>.1 (Finset.mem_insert_self _ _), h.unique⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨List.mem_cons_self, ha⟩
          · obtain ⟨hm, hyes⟩ := h.sound e he
            exact ⟨List.mem_cons_of_mem _ hm, hyes⟩
        · simp [h.idChecks, ha]

@[ext] structure Reader (Fact : Type) (facts producers : Nat) where
  restriction : Fact → Bool
  cursor : Vector Nat producers
  seen : Finset (FactId facts)

def Reader.start (accept : Fact → Bool) : Reader Fact facts producers :=
  ⟨accept, Vector.replicate producers 0, ∅⟩

/-- Count fact access separately from returned IDs and seen-set queries.
There is one directly indexed stream lookup and one cursor lookup per read. -/
structure Work where
  streamLookups : Nat
  cursorLookups : Nat
  retainedProbes : Nat
  liveProbes : Nat
  idChecks : Nat
  returned : Nat
  deriving DecidableEq, Repr

structure Batch (Fact : Type) (facts producers : Nat) where
  entries : List (Entry Fact facts)
  reader : Reader Fact facts producers
  work : Work

/-- Read only one producer and advance its position by the probes performed.
The restriction is evaluated once per selected entry. -/
def read (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) : Batch Fact facts producers :=
  let cursor := r.cursor[p.val]
  let raw := (s.stream p).slice cursor budget
  let candidates := (raw.entries s.catalog).toList
  let out := consume r.restriction r.seen candidates
  let next := cursor + raw.retained.size + raw.live.size
  ⟨out.entries, {r with cursor := r.cursor.set p.val next, seen := out.seen},
   ⟨1, 1, raw.retained.size, raw.live.size, out.idChecks, out.entries.length⟩⟩

def selected (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) : List (Entry Fact facts) :=
  ((s.stream p).history s.catalog).extract r.cursor[p.val] (r.cursor[p.val] + budget) |>.toList

theorem read_delivery (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) :
    let batch := read s r p budget
    DeliveryExact r.restriction r.seen (selected s r p budget)
      ⟨batch.entries, batch.reader.seen, batch.work.idChecks⟩ := by
  have hslice := Stream.slice_exact (s.stream p) s.catalog r.cursor[p.val] budget
  have h := consume_exact r.restriction r.seen ((s.stream p).slice r.cursor[p.val] budget |>.entries s.catalog).toList
  rw [hslice] at h
  simpa only [read, selected, hslice] using h

theorem read_keeps_restriction (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) : (read s r p budget).reader.restriction = r.restriction := rfl

theorem read_cursor_other (s : Store Fact facts producers) (r : Reader Fact facts producers)
    {p q : Fin producers} (hne : p ≠ q) (budget : Nat) :
    (read s r p budget).reader.cursor[q.val] = r.cursor[q.val] := by
  have hn : p.val ≠ q.val := fun e => hne (Fin.ext e)
  simp [read, hn]

theorem read_cursor (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) :
    (read s r p budget).reader.cursor[p.val] = r.cursor[p.val] + (selected s r p budget).length := by
  have h := congrArg Array.size (Stream.slice_exact (s.stream p) s.catalog r.cursor[p.val] budget)
  simp only [Stream.Slice.entries, Array.size_append, Array.size_map] at h
  simp only [read, Vector.getElem_set_self, selected, Array.length_toList]
  omega

theorem read_work (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) :
    let batch := read s r p budget
    batch.work.streamLookups = 1 ∧ batch.work.cursorLookups = 1 ∧
      batch.work.retainedProbes + batch.work.liveProbes = (selected s r p budget).length ∧
      batch.work.returned = batch.entries.length ∧
      batch.work.idChecks = ((selected s r p budget).filter fun e => r.restriction e.2).length := by
  have h := congrArg Array.size (Stream.slice_exact (s.stream p) s.catalog r.cursor[p.val] budget)
  simp only [Stream.Slice.entries, Array.size_append, Array.size_map] at h
  refine ⟨rfl, rfl, ?_, rfl, (read_delivery s r p budget).idChecks⟩
  simpa only [read, selected, Array.length_toList] using h

theorem read_probe_budget (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) :
    (read s r p budget).work.retainedProbes + (read s r p budget).work.liveProbes ≤ budget := by
  rw [(read_work s r p budget).2.2.1]
  simp only [selected, Array.length_toList, Array.size_extract]
  omega

private theorem read_outputs (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (budget : Nat) :
    let batch := read s r p budget
    let result := consume r.restriction r.seen (selected s r p budget)
    batch.entries = result.entries ∧ batch.reader.seen = result.seen := by
  simp only [read, selected, Stream.slice_exact, and_self]

private theorem read_same_selection (s t : Store Fact facts producers) (r : Reader Fact facts producers)
    (toRead : Fin producers) (budget : Nat) (hsel : selected t r toRead budget = selected s r toRead budget) :
    let before := read s r toRead budget
    let after := read t r toRead budget
    after.entries = before.entries ∧ after.reader.seen = before.reader.seen ∧
      after.reader.cursor = before.reader.cursor := by
  obtain ⟨enter₁, seen₁⟩ := read_outputs s r toRead budget
  obtain ⟨enter₂, seen₂⟩ := read_outputs t r toRead budget
  dsimp only at enter₁ seen₁ enter₂ seen₂ ⊢
  rw [hsel] at enter₂ seen₂
  refine ⟨enter₂.trans enter₁.symm, seen₂.trans seen₁.symm, ?_⟩
  apply Vector.ext
  intro i hi
  let q : Fin producers := ⟨i, hi⟩
  change (read t r toRead budget).reader.cursor.get q =
    (read s r toRead budget).reader.cursor.get q
  by_cases he : q = toRead
  · rw [he]
    change (read t r toRead budget).reader.cursor[toRead.val] =
      (read s r toRead budget).reader.cursor[toRead.val]
    rw [read_cursor, read_cursor, hsel]
  · exact (read_cursor_other _ _ (Ne.symm he) budget).trans
      (read_cursor_other _ _ (Ne.symm he) budget).symm

/-- Reclaiming any producer leaves the next batch and continuation unchanged
for a reader at any cursor. The retained and live probe counts can differ. -/
theorem reclaim_replay {s : Store Fact facts producers} (h : s.Valid)
    (r : Reader Fact facts producers) (toReclaim toRead : Fin producers) (count budget : Nat) :
    let before := read s r toRead budget
    let after := read (s.reclaim toReclaim count) r toRead budget
    after.entries = before.entries ∧ after.reader.seen = before.reader.seen ∧
      after.reader.cursor = before.reader.cursor := by
  apply read_same_selection
  unfold selected
  rw [Store.history_reclaim h toReclaim toRead count]

private theorem eligible_append (accept : Fact → Bool) (left right : List (Entry Fact facts))
    (id : FactId facts) : Eligible accept (left ++ right) id ↔
      Eligible accept left id ∨ Eligible accept right id := by
  simp only [Eligible, List.mem_append]
  grind

/-- A reader registered after publication, including after reclamation,
gets every matching fact ID when it requests the full producer prefix. -/
theorem late_reader_coverage (s : Store Fact facts producers) (accept : Fact → Bool)
    (p : Fin producers) (budget : Nat) (hbudget : (s.stream p).length ≤ budget) (id : FactId facts) :
    id ∈ (read s (Reader.start accept) p budget).entries.map Prod.fst ↔
      Eligible accept ((s.stream p).history s.catalog).toList id := by
  rw [(read_delivery s (Reader.start accept) p budget).delivered]
  have hsel : selected s (Reader.start accept) p budget = ((s.stream p).history s.catalog).toList := by
    simp only [selected, Reader.start, Vector.getElem_replicate, Nat.zero_add,
      Array.toList_extract, List.extract_eq_take_drop, List.drop_zero]
    exact List.take_of_length_le (by simpa using hbudget)
  rw [hsel]
  simp [Reader.start]

private theorem resumed_selection (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (firstBudget secondBudget : Nat) :
    selected s r p firstBudget ++ selected s (read s r p firstBudget).reader p secondBudget =
      selected s r p (firstBudget + secondBudget) := by
  let first := read s r p firstBudget
  have hc : first.reader.cursor[p.val] = r.cursor[p.val] +
      (min (r.cursor[p.val] + firstBudget) (s.stream p).length - r.cursor[p.val]) := by
    rw [read_cursor]
    simp only [selected, Array.length_toList, Array.size_extract, Stream.history_size]
  by_cases hbudget : r.cursor[p.val] + firstBudget ≤ (s.stream p).length
  · have hc' : first.reader.cursor[p.val] = r.cursor[p.val] + firstBudget := by
      rw [hc, Nat.min_eq_left hbudget]
      omega
    change selected s r p firstBudget ++ selected s first.reader p secondBudget = _
    simp only [selected, hc', ← Array.toList_append, Array.extract_append_extract]
    congr 2 <;> omega
  · have hremain : ((s.stream p).history s.catalog).size ≤ first.reader.cursor[p.val] := by
      simp only [Stream.history_size]
      rw [hc, Nat.min_eq_right (by omega)]
      omega
    have hstop : ((s.stream p).history s.catalog).size < r.cursor[p.val] + firstBudget := by
      simp only [Stream.history_size]
      omega
    have hcombined : ((s.stream p).history s.catalog).size < r.cursor[p.val] + (firstBudget + secondBudget) := by
      omega
    change selected s r p firstBudget ++ selected s first.reader p secondBudget = _
    simp only [selected, Array.extract_empty_of_size_le_start hremain, Array.toList_empty, List.append_nil,
      Array.extract_of_size_lt hstop, Array.extract_of_size_lt hcombined]

/-- A resumed reader covers the same IDs as one read over the combined
budget on an unchanged logical snapshot. -/
theorem resumed_coverage (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (p : Fin producers) (firstBudget secondBudget : Nat) (id : FactId facts) :
    let first := read s r p firstBudget
    let resumed := read s first.reader p secondBudget
    id ∈ resumed.reader.seen ↔ id ∈ r.seen ∨
      Eligible r.restriction (selected s r p (firstBudget + secondBudget)) id := by
  let first := read s r p firstBudget
  have hsel := resumed_selection s r p firstBudget secondBudget
  dsimp only
  have ha := (read_delivery s r p firstBudget).seen id
  have hb := (read_delivery s first.reader p secondBudget).seen id
  rw [read_keeps_restriction] at hb
  rw [hb, ha, ← hsel, eligible_append, or_assoc]

theorem resumed_after_reclaim_coverage {s : Store Fact facts producers} (h : s.Valid)
    (r : Reader Fact facts producers) (p q : Fin producers) (count firstBudget nextBudget : Nat)
    (id : FactId facts) :
    let first := read s r p firstBudget
    let resumed := read (s.reclaim q count) first.reader p nextBudget
    id ∈ resumed.reader.seen ↔ id ∈ r.seen ∨
      Eligible r.restriction (selected s r p (firstBudget + nextBudget)) id := by
  dsimp only
  rw [(reclaim_replay h (read s r p firstBudget).reader q p count nextBudget).2.1]
  exact resumed_coverage s r p firstBudget nextBudget id

/-- Publishing while a reader is suspended keeps the already scanned prefix
unchanged and makes the new entry available at the next producer position. -/
theorem resumed_after_publication_coverage (s : Store Fact facts producers)
    (r : Reader Fact facts producers) (p : Fin producers) (firstBudget nextBudget : Nat)
    (hbudget : r.cursor[p.val] + firstBudget ≤ (s.stream p).length) (published id : FactId facts) :
    let after := s.publish p published
    let first := read s r p firstBudget
    let resumed := read after first.reader p nextBudget
    id ∈ resumed.reader.seen ↔ id ∈ r.seen ∨
      Eligible r.restriction (selected after r p (firstBudget + nextBudget)) id := by
  let after := s.publish p published
  have hselection : selected after r p firstBudget = selected s r p firstBudget := by
    unfold selected
    rw [Store.history_publish, Array.extract_push_of_le (by simpa using hbudget)]
  obtain ⟨_, hseen, hcursor⟩ := read_same_selection s after r p firstBudget hselection
  have hreader : (read after r p firstBudget).reader = (read s r p firstBudget).reader :=
    Reader.ext rfl hcursor hseen
  have h := resumed_coverage after r p firstBudget nextBudget id
  dsimp only at h ⊢
  rw [hreader] at h
  exact h

/-- Returned payloads agree with the immutable catalog even across producers
and replay from a reclaimed prefix. -/
theorem read_resolves {s : Store Fact facts producers} (hv : s.Valid)
    (r : Reader Fact facts producers) (p : Fin producers) (budget : Nat) {entry : Entry Fact facts}
    (he : entry ∈ (read s r p budget).entries) : resolve s.catalog entry.1 = entry := by
  have h := ((read_delivery s r p budget).sound entry he).1
  apply Stream.history_resolves (hv p)
  change entry ∈ (((s.stream p).history s.catalog).extract _ _).toList at h
  have hin : entry ∈ ((s.stream p).history s.catalog).extract r.cursor[p.val] (r.cursor[p.val] + budget) := by
    exact Array.mem_toList_iff.1 h
  obtain ⟨i, hi, eq⟩ := Array.getElem_of_mem hin
  rw [Array.getElem_extract] at eq
  exact eq ▸ Array.getElem_mem (Array.getElem_extract_aux hi)

/-- The reader suppresses repeated deliveries of an eligible logical ID
even when the next read services a different supporting producer. -/
theorem no_redelivery (s : Store Fact facts producers) (r : Reader Fact facts producers)
    (first next : Fin producers) (firstBudget nextBudget : Nat) (id : FactId facts)
    (h : id ∈ (read s r first firstBudget).entries.map Prod.fst) :
    id ∉ (read s (read s r first firstBudget).reader next nextBudget).entries.map Prod.fst := by
  have h' := ((read_delivery s r first firstBudget).delivered id).1 h
  have hseen := ((read_delivery s r first firstBudget).seen id).2 (Or.inr h'.2)
  exact fun he => (((read_delivery s (read s r first firstBudget).reader next nextBudget).delivered id).1 he).1 hseen

/-- Growing another producer by any number of entries changes neither the
selected producer's batch nor any work counter of that read. -/
theorem read_after_unrelated (s : Store Fact facts producers) (r : Reader Fact facts producers)
    {p q : Fin producers} (hne : p ≠ q) (ids : List (FactId facts)) (budget : Nat) :
    read (s.publishMany q ids) r p budget = read s r p budget := by
  simp only [read, s.stream_publishMany_other hne, Store.catalog_publishMany]

/-- A concrete parameterized check. The irrelevant producer can publish an
arbitrarily long prefix; the selected reader performs one live fact probe. -/
theorem unrelated_prefix_work (irrelevant : Nat) :
    let s : Store Bool 2 2 := (Store.empty #v[true, false]).publish 0 0
    let r := Reader.start id
    (read (s.publishMany 1 (List.replicate irrelevant 1)) r 0 1).work = ⟨1, 1, 0, 1, 1, 1⟩ := by
  dsimp only
  rw [read_after_unrelated _ _ (by decide : (0 : Fin 2) ≠ 1)]
  simp [read, Store.empty, Store.publish, Store.stream, Reader.start, Stream.empty, Stream.publish,
    Stream.slice, Stream.Slice.entries, resolve, consume]

end RwLog.Optimized.ProducerStreams
