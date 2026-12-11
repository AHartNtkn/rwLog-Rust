import RwLogVerified.ScheduledSnapshot

/-!
# Snapshot reports from the combined native observer

Each reported pair belongs to the same selected producer prefixes as the
cursor supplied to the observer. The final cursor retains its store and
the attempted-pair accounting through every protected or spare slot.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.ScheduledSnapshot

open rwlog_core
open RwLogVerified.RequiredScheduleTrace (Scheduled)
open RwLogVerified.SnapshotJoin (Join CursorAt)

def snapshotPairs : scheduled_snapshot.SpareReports → List Pair
  | .Empty => []
  | .Observed event tail => RwLogVerified.SnapshotJoin.reports event ++ snapshotPairs tail

private theorem bind_ok_result {α β : Type} {m : Result α} {f : α → Result β} {out : β}
    (h : Aeneas.Std.bind m f = ok out) : ∃ x, m = ok x ∧ f x = ok out := by
  have hs : (Aeneas.Std.bind m f) ⦃ x => x = out ⦄ := by rw [h, WP.spec_ok]
  cases m using Result.cases with
  | ret a =>
    rw [Aeneas.Std.bind_ok] at h
    exact ⟨a, rfl, h⟩
  | vis e k =>
    rw [Aeneas.Std.bind_vis, WP.spec_vis] at hs
    exact hs.elim
  | div =>
    rw [Aeneas.Std.bind_div, WP.spec_div] at hs
    exact hs.elim

private theorem spare_of_tick (state : Scheduled) (snapshot : Join) (left right : List RawEntry)
    (seen : List Pair) (h : CursorAt snapshot left right seen) (turn : scheduled_snapshot.Tick)
    (ht : scheduled_snapshot.tick state snapshot = ok turn) :
    SpareAt snapshot left right seen turn := by
  have he := ht
  unfold scheduled_snapshot.tick at he
  obtain ⟨slot, hslot, _⟩ := bind_ok_result he
  have hr : state.tick ⦃ _ => True ⦄ := by rw [hslot, WP.spec_ok]; trivial
  have hspec := tick_spec state snapshot left right seen h (fun _ => True) hr
  rw [ht, WP.spec_ok] at hspec
  exact hspec.2

theorem observe_snapshot_preserves (state : Scheduled) (snapshot : Join) (slots : Usize)
    (left right : List RawEntry) (seen : List Pair) (h : CursorAt snapshot left right seen)
    (out : scheduled_snapshot.Observation)
    (hout : scheduled_snapshot.observe state snapshot slots = ok out) :
    out.snapshot.store = snapshot.store ∧ CursorAt out.snapshot left right
      (seen ++ snapshotPairs out.spare) := by
  rw [scheduled_snapshot.observe] at hout
  split at hout
  · have he := Result.ok_injective hout
    subst out
    simpa [snapshotPairs] using And.intro (Eq.refl snapshot.store) h
  · rename_i hnonzero
    obtain ⟨turn, hturn, hrest⟩ := bind_ok_result hout
    have ht := spare_of_tick state snapshot left right seen h turn hturn
    have hword : (1#usize).val ≤ slots.val := by scalar_tac
    have hpositive : 0 < slots.val := by
      change 1 ≤ slots.val at hword
      omega
    have hread := Usize.sub_spec (x := slots) (y := 1#usize) hword
    obtain ⟨remaining, hsub, hpos⟩ : ∃ remaining, slots - 1#usize = ok remaining ∧
        remaining.val < slots.val := by
      cases he : slots - 1#usize using Result.cases with
      | ret value =>
        rw [he, WP.spec_ok] at hread
        have hv : value.val = slots.val - 1 := hread.1
        exact ⟨value, rfl, by rw [hv]; omega⟩
      | vis e k =>
        rw [he, WP.spec_vis] at hread
        exact hread.elim
      | div =>
        rw [he, WP.spec_div] at hread
        exact hread.elim
    cases hp : turn.protected with
    | Speculated next =>
      obtain ⟨event, hspare, hw⟩ : ∃ event, turn.spare = some event ∧
          RwLogVerified.SnapshotJoin.TickAt snapshot turn.snapshot left right seen event := by
        simpa only [SpareAt, hp] using ht
      simp only [hp, hsub, Aeneas.Std.bind_ok] at hrest
      obtain ⟨tail, htail, hdone⟩ := bind_ok_result hrest
      rw [hspare] at hdone
      have he := Result.ok_injective hdone
      subst out
      have hr := observe_snapshot_preserves next turn.snapshot remaining left right
        (seen ++ RwLogVerified.SnapshotJoin.reports event) hw.cursor tail htail
      refine ⟨hr.1.trans hw.sameStore, ?_⟩
      simpa only [snapshotPairs, List.append_assoc] using hr.2
    | Emitted depth answers next =>
      have hkeep : turn.spare = none ∧ turn.snapshot = snapshot := by
        simpa only [SpareAt, hp] using ht
      have hsame := hkeep.2
      simp only [hp, hsub, Aeneas.Std.bind_ok] at hrest
      obtain ⟨tail, htail, hdone⟩ := bind_ok_result hrest
      have he := Result.ok_injective hdone
      subst out
      rw [hsame] at htail
      exact observe_snapshot_preserves next snapshot remaining left right seen h tail htail
    | Complete depth answers unfolding =>
      have hkeep : turn.spare = none ∧ turn.snapshot = snapshot := by
        simpa only [SpareAt, hp] using ht
      have hsame := hkeep.2
      simp only [hp] at hrest
      have he := Result.ok_injective hrest
      subst out
      simpa [hsame, snapshotPairs] using And.intro (Eq.refl snapshot.store) h
    | DepthLimit depth answers unfolding =>
      have hkeep : turn.spare = none ∧ turn.snapshot = snapshot := by
        simpa only [SpareAt, hp] using ht
      have hsame := hkeep.2
      simp only [hp] at hrest
      have he := Result.ok_injective hrest
      subst out
      simpa [hsame, snapshotPairs] using And.intro (Eq.refl snapshot.store) h
    | SlotLimit next =>
      have hkeep : turn.spare = none ∧ turn.snapshot = snapshot := by
        simpa only [SpareAt, hp] using ht
      have hsame := hkeep.2
      simp only [hp] at hrest
      have he := Result.ok_injective hrest
      subst out
      simpa [hsame, snapshotPairs] using And.intro (Eq.refl snapshot.store) h
termination_by slots.val

/-- A published spare pair can be resolved against the original
snapshot catalog and has equal payload keys in the captured prefixes. -/
theorem observe_snapshot_pairs_sound (state : Scheduled) (snapshot : Join) (slots : Usize)
    (left right : List RawEntry) (seen : List Pair) (h : CursorAt snapshot left right seen)
    (out : scheduled_snapshot.Observation)
    (hout : scheduled_snapshot.observe state snapshot slots = ok out)
    {pair : Pair} (hp : pair ∈ snapshotPairs out.spare) :
    ∃ l ∈ left, ∃ r ∈ right,
      l = RwLogVerified.ProducerStreams.resolve snapshot.store.catalog.val pair.left ∧
      r = RwLogVerified.ProducerStreams.resolve snapshot.store.catalog.val pair.right ∧
      r.payload = l.payload := by
  obtain ⟨hstore, hcursor⟩ := observe_snapshot_preserves state snapshot slots left right seen h out hout
  have hs := hcursor.sound_ids (List.mem_append.mpr (Or.inr hp))
  rwa [hstore] at hs

end RwLogVerified.ScheduledSnapshot
