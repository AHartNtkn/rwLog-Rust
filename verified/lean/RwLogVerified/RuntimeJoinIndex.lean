import RwLogVerified.RuntimeJoinCursor
import RwLogVerified.RuntimeAgenda
import RwLogVerified.Runtime.Term.Views
import RwLogVerified.RuntimeRelay
import RwLog.Runtime.JoinIndex
import Mathlib.Data.List.Nodup

/-! Exact compatibility bands in the Rust head index. The HashMap lookup
view supplies a vector for each key and frames all unmodified keys. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda
open RwLog RwLog.Runtime RwLog.Runtime.SchedulerInvariant

namespace RwLogVerified.RuntimeJoinIndex

open RwLogVerified.RuntimeJoinCursor

def bucketFor (keys : List HeadKey) (key : HeadKey) : List Nat :=
  (List.range keys.length).filter (fun index => decide (keys[index]? = some key))

theorem mem_bucketFor (keys : List HeadKey) (key : HeadKey) (i : Nat) :
    i ∈ bucketFor keys key ↔ keys[i]? = some key := by
  simp only [bucketFor, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun read => ⟨(List.getElem?_eq_some_iff.mp read).1, read⟩⟩

abbrev NativeHead := rwlog_term.view.JoinHead

def decodeHead (names : Nat → Sym) : NativeHead → HeadKey
  | .Open => .openSlot
  | .Symbol symbol => .symbol (names symbol.val)
  | .Application => .application

def Fits (names : Nat → Sym) (head : NativeHead) (value : GTerm) : Prop :=
  match head with
  | .Open => True
  | .Symbol code => value = .sym (names code.val)
  | .Application => ∃ left right, value = .app left right

open RwLogVerified.Runtime.Term (HeadAt TermAt joinHeadAt joinHeadOfNode checked_join_head_spec)

private theorem key_fits_binding {nodes : Slice rwlog_term.view.Node} {names : Nat → Sym}
    {width : Nat} {term : rwlog_term.view.View} {pat : Pat} (decoded : TermAt nodes names width term pat)
    (witness : Nat → GTerm) :
    Fits names (joinHeadOfNode nodes.val[term.term.val]?) (pat.bind witness) := by
  cases decoded with
  | var root =>
    obtain ⟨_, stored, _, _⟩ := root
    simp [stored, Fits, joinHeadOfNode]
  | sym root =>
    rw [show nodes.val[term.term.val]? = some (.Sym _) from root]
    rfl
  | app root _ _ =>
    obtain ⟨stored, _, _, _, _⟩ := root
    rw [stored]
    exact ⟨_, _, rfl⟩

/-- One scoped row that admits a concrete value at the join slot always
fits the native constructor key selected from its stored columns. -/
theorem checked_head_fits_spec (nodes : Slice rwlog_term.view.Node) (columns : Slice (Usize × Usize))
    (names : Nat → Sym) (width : Nat) (slot : Usize) (candidate : Option Usize)
    (witness : Nat → GTerm) (value : GTerm)
    (readColumn : ∀ (index term : Usize), columns.val[index.val]? = some (slot, term) →
      ∃ pat, TermAt nodes names width ⟨term, 0#usize⟩ pat ∧ pat.bind witness = value) :
    rwlog_term.view.checked_join_head nodes columns slot candidate ⦃ head => Fits names head value ⦄ := by
  apply WP.spec_mono (checked_join_head_spec nodes columns slot candidate)
  intro head readback
  rw [readback]
  cases candidate with
  | none => trivial
  | some index =>
    unfold joinHeadAt
    cases stored : columns.val[index.val]? with
    | none => simp [stored, joinHeadOfNode, Fits]
    | some column =>
      obtain ⟨found, term⟩ := column
      by_cases requested : found = slot
      · subst found
        obtain ⟨pattern, decoded, rfl⟩ := readColumn index term stored
        simpa [stored] using key_fits_binding decoded witness
      · simp [stored, requested, joinHeadOfNode, Fits]

/-- Injective arena symbol IDs make the exact-head bucket equivalence
coincide with the semantic constructor key equivalence. -/
theorem decode_head_injective {names : Nat → Sym} (injective : Function.Injective names) :
    Function.Injective (decodeHead names) := by
  intro left right equal
  cases left <;> cases right <;> simp [decodeHead] at equal ⊢
  exact UScalar.val_eq_imp _ _ (injective equal)

theorem fits_common_compatible {names : Nat → Sym} {left right : NativeHead} {value : GTerm}
    (lhs : Fits names left value) (rhs : Fits names right value) :
    HeadKey.Compatible (decodeHead names left) (decodeHead names right) := by
  cases left <;> cases right <;> simp [decodeHead, HeadKey.Compatible, Fits] at lhs rhs ⊢
  · rw [lhs] at rhs
    exact RwLog.Term.sym.inj rhs
  · obtain ⟨_, _, applied⟩ := rhs
    rw [lhs] at applied
    cases applied
  · obtain ⟨_, _, applied⟩ := lhs
    rw [rhs] at applied
    cases applied

private theorem bucket_nodup (keys : List HeadKey) (key : HeadKey) :
    (bucketFor keys key).Nodup :=
  List.Nodup.filter _ (List.nodup_range)

private theorem bucket_disjoint (keys : List HeadKey) (key : HeadKey) (rigid : key ≠ .openSlot) :
    (bucketFor keys key).Disjoint (bucketFor keys .openSlot) := by
  intro i exactKey openKey
  exact rigid (Option.some.inj (((mem_bucketFor keys key i).mp exactKey).symm.trans
    ((mem_bucketFor keys .openSlot i).mp openKey)))

/-- The native map adapter is modeled only by exact key lookup, including
empty buckets for absent keys. Rows occur in strictly increasing index order. -/
def BucketsAt (lookup : HeadKey → List Usize) (keys : List HeadKey) : Prop :=
  ∀ key, (lookup key).map UScalar.val = bucketFor keys key

private theorem bucketFor_append (keys : List HeadKey) (key arrival : HeadKey) :
    bucketFor (keys ++ [arrival]) key =
      bucketFor keys key ++ (if key = arrival then [keys.length] else []) := by
  have preserve : (List.range keys.length).filter
        (fun i => decide ((keys ++ [arrival])[i]? = some key)) = bucketFor keys key := by
    apply List.filter_congr
    intro i member
    rw [List.getElem?_append_left (List.mem_range.mp member)]
  have last : (keys ++ [arrival])[keys.length]? = some arrival := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  simp only [bucketFor, List.length_append, List.length_singleton, List.range_succ, List.filter_append]
  rw [preserve, List.filter_cons, last]
  cases matchesKey : decide (arrival = key) <;> simp_all [eq_comm (a := arrival), bucketFor]

/-- A successful checked append to one HashMap bucket preserves the total
index partition, given the exact lookup and frame laws of that map write. -/
theorem index_append {before after : HeadKey → List Usize} {keys : List HeadKey}
    (index : Usize) (arrived : HeadKey) (captured : BucketsAt before keys)
    (next : index.val = keys.length)
    (changed : after arrived = before arrived ++ [index])
    (frame : ∀ key, key ≠ arrived → after key = before key) :
    BucketsAt after (keys ++ [arrived]) := by
  intro key
  rw [bucketFor_append]
  by_cases selected : key = arrived
  · subst key
    simp [changed, captured arrived, next]
  · simp [frame key selected, captured key, selected]

/-- On successful delivery of the next global index, the selected vector
append has enough room and cannot hit an old row from the same bucket. -/
theorem append_arrival_spec (keys : List HeadKey) (key : HeadKey) (bucketRows : Vec Usize)
    (row : Usize) (known : bucketRows.val.map UScalar.val = bucketFor keys key)
    (next : row.val = keys.length) (room : keys.length < Usize.max) :
    candidates.append_index bucketRows row ⦃ out =>
      out.1 = true ∧ out.2.val = bucketRows.val ++ [row] ⦄ := by
  step with append_index_spec bucketRows row as ⟨out, written⟩
  rcases out with ⟨success, after⟩
  cases success with
  | true => exact ⟨rfl, written.1⟩
  | false =>
    change _ ∧ (bucketRows.val.length = Usize.max ∨
      ∃ last, bucketRows.val.getLast? = some last ∧ row.val ≤ last.val) at written
    rcases written.2 with full | ⟨last, stored, outOfOrder⟩
    · have bounded : (bucketFor keys key).length ≤ keys.length := by
        unfold bucketFor
        exact (List.length_filter_le _ _).trans (by simp)
      have size := congrArg List.length known
      simp only [List.length_map, full] at size
      omega
    · have present : last.val ∈ bucketFor keys key := by
        rw [← known]
        exact List.mem_map.mpr ⟨last, List.mem_of_getLast? stored, rfl⟩
      have prior := (List.getElem?_eq_some_iff.mp ((mem_bucketFor keys key last.val).mp present)).1
      omega

def Eligible (keys : List HeadKey) (key : HeadKey) (index : Nat) : Prop :=
  ∃ other, keys[index]? = some other ∧ key.Compatible other

private theorem exact_rigid (keys : List HeadKey) (key : HeadKey) (rigid : key ≠ .openSlot) (i : Nat) :
    i ∈ bucketFor keys key ++ bucketFor keys .openSlot ↔ Eligible keys key i := by
  rw [List.mem_append, mem_bucketFor, mem_bucketFor]
  constructor
  · rintro (same | wild)
    · exact ⟨key, same, Or.inr (Or.inr rfl)⟩
    · exact ⟨.openSlot, wild, Or.inr (Or.inl rfl)⟩
  · rintro ⟨other, read, compatible⟩
    rcases compatible with openArrival | openOther | same
    · exact (rigid openArrival).elim
    · exact Or.inr (openOther ▸ read)
    · exact Or.inl (same.symm ▸ read)

private theorem exact_open (keys : List HeadKey) (i : Nat) :
    i ∈ List.range keys.length ↔ Eligible keys .openSlot i := by
  rw [List.mem_range]
  constructor
  · intro within
    exact ⟨keys[i], List.getElem?_eq_some_iff.mpr ⟨within, rfl⟩, Or.inl rfl⟩
  · rintro ⟨_, stored, _⟩
    exact (List.getElem?_eq_some_iff.mp stored).1

structure FrozenAt (keys : List HeadKey) (key : HeadKey) (same openRows : List Usize)
    (frozen : candidates.Frozen) : Prop where
  valid : RuntimeJoinCursor.valid same openRows frozen.cursor
  unique : (remaining same openRows frozen.cursor).Nodup
  count : frozen.count.val = (remaining same openRows frozen.cursor).length
  exact : ∀ i, i ∈ remaining same openRows frozen.cursor ↔ Eligible keys key i

/-- Freezing the indexed candidates retains every row that can match
the arrival's concrete join value. The two Fits premises follow from
the live checked head reads on those rows. -/
theorem frozen_contains_shared_value {names : Nat → Sym} {left right : NativeHead} {value : GTerm}
    {keys : List HeadKey} {index : Nat} {same openRows : List Usize} {frozen : candidates.Frozen}
    (captured : FrozenAt keys (decodeHead names left) same openRows frozen)
    (stored : keys[index]? = some (decodeHead names right))
    (lhs : Fits names left value) (rhs : Fits names right value) :
    index ∈ remaining same openRows frozen.cursor :=
  (captured.exact index).mpr ⟨_, stored, fits_common_compatible lhs rhs⟩

/-- An open arrival can match every preceding opposite row. -/
theorem freeze_open_spec (keys : List HeadKey) (same openRows : List Usize) (limit : Usize)
    (length : limit.val = keys.length) :
    candidates.freeze_all limit ⦃ out => FrozenAt keys .openSlot same openRows out ⦄ := by
  step with freeze_all_spec limit as ⟨out, cursor, count⟩
  have contents : remaining same openRows out.cursor = List.range keys.length := by
    rw [cursor]
    simp [remaining, length, List.range_eq_range']
  refine ⟨?_, contents ▸ List.nodup_range, ?_, ?_⟩
  · rw [cursor]
    exact Nat.zero_le _
  · rw [contents, List.length_range, count, length]
  · intro i
    rw [contents]
    exact exact_open keys i

/-- Rigid arrivals capture only the exact-head and open buckets, which
are disjoint and contain every compatible index in the preceding prefix. -/
theorem freeze_rigid_spec (keys : List HeadKey) (key : HeadKey) (rigid : key ≠ .openSlot)
    (same openRows : Slice Usize) (limit : Usize) (length : limit.val = keys.length)
    (sameAt : same.val.map UScalar.val = bucketFor keys key)
    (openAt : openRows.val.map UScalar.val = bucketFor keys .openSlot) :
    candidates.freeze_matching same.len openRows.len limit ⦃ out =>
      ∃ frozen, out = some frozen ∧ FrozenAt keys key same.val openRows.val frozen ⦄ := by
  have separate := bucket_disjoint keys key rigid
  have unique := (bucket_nodup keys key).append (bucket_nodup keys .openSlot) separate
  have bounded : (bucketFor keys key ++ bucketFor keys .openSlot).length ≤ keys.length := by
    have contained : bucketFor keys key ++ bucketFor keys .openSlot ⊆ List.range keys.length := by
      intro i member
      have eligible := (exact_rigid keys key rigid i).mp member
      obtain ⟨other, read, _⟩ := eligible
      exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp read).1
    simpa using unique.length_le_of_subset contained
  have fits : same.val.length + openRows.val.length ≤ limit.val := by
    rw [← sameAt, ← openAt] at bounded
    simpa [length] using bounded
  step with freeze_matching_spec same.len openRows.len limit as ⟨out, exactFreeze⟩
  cases out with
  | none =>
    change limit.val < same.val.length + openRows.val.length at exactFreeze
    omega
  | some frozen =>
    obtain ⟨layout, count, _⟩ := exactFreeze
    have sameContent : bucket same.val ⟨0#usize, same.len⟩ = bucketFor keys key := by
      simpa [bucket, window, Slice.len] using sameAt
    have openContent : bucket openRows.val ⟨0#usize, openRows.len⟩ = bucketFor keys .openSlot := by
      simpa [bucket, window, Slice.len] using openAt
    have contents : remaining same.val openRows.val frozen.cursor =
        bucketFor keys key ++ bucketFor keys .openSlot := by
      rw [layout]
      simp only [remaining, sameContent, openContent]
    refine ⟨frozen, rfl, ?_, contents ▸ unique, ?_, ?_⟩
    · rw [layout]
      refine ⟨Nat.zero_le _, le_rfl, Nat.zero_le _, le_rfl, ?_⟩
      simpa only [sameContent, openContent] using separate
    · rw [contents, List.length_append, ← sameAt, ← openAt, List.length_map, List.length_map]
      exact count
    · intro i
      rw [contents]
      exact exact_rigid keys key rigid i

inductive WantedAt (keys : List HeadKey) (same openRows : Slice Usize) :
    HeadKey → candidates.Wanted → Prop where
  | all : WantedAt keys same openRows .openSlot .All
  | matching (key : HeadKey) (rigid : key ≠ .openSlot)
      (sameAt : same.val.map UScalar.val = bucketFor keys key)
      (openAt : openRows.val.map UScalar.val = bucketFor keys .openSlot) :
      WantedAt keys same openRows key (.Matching same.len openRows.len)

def PairAt (left : Bool) (arrived : Usize) (candidates : List Nat) (i j : Nat) : Prop :=
  if left then i = arrived.val ∧ j ∈ candidates else i ∈ candidates ∧ j = arrived.val

private theorem eligible_bound (keys : List HeadKey) (key : HeadKey) (index : Nat)
    (eligible : Eligible keys key index) : index < keys.length := by
  obtain ⟨_, stored, _⟩ := eligible
  exact (List.getElem?_eq_some_iff.mp stored).1

/-- No semantic join can be skipped merely because the two heads differ
when one recorded column is open. Less general rigid pairs must agree on
their top constructor. -/
theorem compatible_pair_is_eligible (keys : List HeadKey) (index : Nat)
    (incoming opposite : Option Pat) (incomingScope oppositeScope : Nat → GTerm) (value : GTerm)
    (keysAt : keys[index]? = some (HeadKey.ofColumn opposite))
    (leftHolds : HeadKey.ColumnHolds incoming incomingScope value)
    (rightHolds : HeadKey.ColumnHolds opposite oppositeScope value) :
    Eligible keys (HeadKey.ofColumn incoming) index :=
  ⟨_, keysAt, HeadKey.compatible_of_common_column leftHolds rightHolds⟩

structure AdmissionAt (left : Bool) (row lSeen rSeen : Usize) (keys : List HeadKey)
    (key : HeadKey) (same openRows : List Usize) (admitted : candidates.Admission) : Prop where
  counters : RuntimeAgenda.JoinAt left row lSeen rSeen (some admitted.update)
  frozen : FrozenAt keys key same openRows admitted.frozen
  owns : ∀ i j, PairAt left row (remaining same openRows admitted.frozen.cursor) i j ↔
    Enters (lSeen.val, rSeen.val) (admitted.update.left_seen.val, admitted.update.right_seen.val) i j ∧
      Eligible keys key (if left then j else i)

private theorem owns_exact (left : Bool) (row lSeen rSeen : Usize) (keys : List HeadKey)
    (key : HeadKey) (same openRows : List Usize) (update : JoinStep) (frozen : candidates.Frozen)
    (counters : RuntimeAgenda.JoinAt left row lSeen rSeen (some update))
    (limit : update.opposite_limit.val = keys.length)
    (selects : FrozenAt keys key same openRows frozen)
    (i j : Nat) :
    PairAt left row (remaining same openRows frozen.cursor) i j ↔
      Enters (lSeen.val, rSeen.val) (update.left_seen.val, update.right_seen.val) i j ∧
      Eligible keys key (if left then j else i) := by
  cases left with
  | false =>
    obtain ⟨current, l, r, sameLimit⟩ := counters
    change row.val = rSeen.val at current
    change i ∈ remaining same openRows frozen.cursor ∧ j = row.val ↔
      Enters (lSeen.val, rSeen.val) (update.left_seen.val, update.right_seen.val) i j ∧ Eligible keys key i
    rw [selects.exact, l, r, current, right_enters]
    rw [sameLimit] at limit
    constructor
    · rintro ⟨candidate, rfl⟩
      exact ⟨⟨limit ▸ eligible_bound keys key i candidate, rfl⟩, candidate⟩
    · rintro ⟨⟨_, position⟩, candidate⟩
      exact ⟨candidate, position⟩
  | true =>
    obtain ⟨current, l, r, sameLimit⟩ := counters
    change row.val = lSeen.val at current
    change i = row.val ∧ j ∈ remaining same openRows frozen.cursor ↔
      Enters (lSeen.val, rSeen.val) (update.left_seen.val, update.right_seen.val) i j ∧ Eligible keys key j
    rw [selects.exact, l, r, current, left_enters]
    rw [sameLimit] at limit
    constructor
    · rintro ⟨rfl, candidate⟩
      exact ⟨⟨rfl, limit ▸ eligible_bound keys key j candidate⟩, candidate⟩
    · rintro ⟨⟨position, _⟩, candidate⟩
      exact ⟨position, candidate⟩

/-- Exact production admission. The extracted code consumes the next
left or right arrival and captures the compatible rows from the other
reader's retained prefix in a single checked operation. -/
theorem admit_spec (left : Bool) (row lSeen rSeen : Usize) (keys : List HeadKey)
    (key : HeadKey) (same openRows : Slice Usize) (wanted : candidates.Wanted)
    (matching : WantedAt keys same openRows key wanted)
    (length : (if left then rSeen.val else lSeen.val) = keys.length) :
    candidates.admit left row lSeen rSeen wanted ⦃ out =>
      match out with
      | none => RuntimeAgenda.JoinAt left row lSeen rSeen none
      | some admitted => AdmissionAt left row lSeen rSeen keys key same.val openRows.val admitted ⦄ := by
  unfold candidates.admit
  step with RuntimeAgenda.join_prefix_spec left row lSeen rSeen as ⟨out, checked⟩
  cases out with
  | none =>
    exact (WP.spec_ok _).mpr checked
  | some update =>
    have limit : update.opposite_limit.val = keys.length := by
      cases left with
      | false =>
        obtain ⟨_, _, _, h⟩ := checked
        rw [h]
        exact length
      | true =>
        obtain ⟨_, _, _, h⟩ := checked
        rw [h]
        exact length
    cases matching with
    | all =>
      step with freeze_open_spec keys same.val openRows.val update.opposite_limit limit as ⟨frozen, selects⟩
      exact ⟨checked, selects, owns_exact left row lSeen rSeen keys .openSlot
        same.val openRows.val update frozen checked limit selects⟩
    | matching key rigid sameAt openAt =>
      step with freeze_rigid_spec keys key rigid same openRows update.opposite_limit limit sameAt openAt
        as ⟨out, frozen, chosen, selects⟩
      subst out
      rw [WP.spec_ok]
      exact ⟨checked, selects, owns_exact left row lSeen rSeen keys key same.val openRows.val
        update frozen checked limit selects⟩

open RuntimeRelay (OnSuccess)

structure ArrivalView (S Key : Type) where
  seen : S → Usize → Usize × Usize
  buckets : S → Usize → Bool → Key → Slice Usize × Slice Usize
  pairs : S → Usize
  indexed : S → candidates.JoinArrival → Key → S → Prop
  recorded : S → Usize → JoinStep → Usize → S → Prop
  enqueued : S → candidates.JoinWork Key → S → Prop

structure ArrivalHostAt {S Key Error : Type} (native : candidates.ArrivalSink S Key Error)
    (view : ArrivalView S Key) : Prop where
  seen : ∀ s target, native.seen s target ⦃ out => out = view.seen s target ⦄
  buckets : ∀ s target left key, native.bucket_lengths s target left key ⦃ out =>
    out = ((view.buckets s target left key).1.len, (view.buckets s target left key).2.len) ⦄
  index : ∀ s arrival key, native.index_row s arrival key ⦃ (result, after) =>
    OnSuccess result fun _ => view.indexed s arrival key after ∧ view.pairs after = view.pairs s ⦄
  pairs : ∀ s, native.pairs s ⦃ out => out = view.pairs s ⦄
  record : ∀ s target step due, native.record_admission s target step due ⦃ after =>
    view.recorded s target step due after ∧ view.seen after target = (step.left_seen, step.right_seen) ∧
    view.pairs after = due ⦄
  enqueue : ∀ s work, native.enqueue_pairs s work ⦃ (result, after) =>
    OnSuccess result fun _ => view.enqueued s work after ∧
      view.seen after work.arrival.target = view.seen s work.arrival.target ∧ view.pairs after = view.pairs s ⦄

/-- Frame even the callbacks that reject an index write or a queue append. -/
structure ArrivalStepsAt {S Key Error : Type} (native : candidates.ArrivalSink S Key Error)
    (step : S → S → Prop) : Prop where
  index : ∀ state arrival key, native.index_row state arrival key ⦃ out => step state out.2 ⦄
  record : ∀ state target update due, native.record_admission state target update due ⦃ after => step state after ⦄
  enqueue : ∀ state work, native.enqueue_pairs state work ⦃ out => step state out.2 ⦄

section JoinAgenda

open RuntimeRelay (AgendaStep)
open RuntimeProducer (workOwner)

variable {S Job Publish Reduce Key Error : Type}
variable {pending : S → List (queue.Ticketed (producer.Work Job Publish Reduce Key))}
variable {first allocated : S → U64} {rowWork : S → Usize → Nat}

private def arrivalFrame
    (pending : S → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (first allocated : S → U64) (rowWork : S → Usize → Nat) (before after : S) : Prop :=
  first after = first before ∧ allocated after = allocated before ∧ pending after = pending before ∧
    ∀ table, rowWork after table = rowWork before table

/-- The Engine pushes the exact frozen `.Join` payload using the selected
producer cell. A missing table returns before that native admission. -/
def JoinEnqueueAt (pending : S → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (first allocated : S → U64) (rowWork : S → Usize → Nat)
    (invalid : Error) (errorOf : producer.ProducerError → Error)
    (before : S) (work : candidates.JoinWork Key) (result : core.result.Result Unit Error) (after : S) : Prop :=
  (result = .Err invalid ∧ after = before) ∨
    ∃ (owner : producer.Producer) (nextOwner : Option producer.Producer)
      (probe nextProbe : Option completion.ComponentProbe)
      (nativeResult : core.result.Result Unit producer.ProducerError),
      result = (match nativeResult with | .Ok _ => .Ok () | .Err error => .Err (errorOf error)) ∧
      RuntimeProducer.AdmissionAt (pending before) (allocated before) (.Join work) (some owner) probe nativeResult
        (pending after) nextProbe (allocated after) nextOwner ∧
      first after = first before ∧ owner.outstanding.val = rowWork before work.arrival.target ∧
      ∀ table, rowWork after table = if work.arrival.target = table then
        (nextOwner.map (fun cell => cell.outstanding.val)).getD (rowWork before table) else rowWork before table

/-- The failed native push leaves the producer cell, queue and allocation
frontier unchanged. Success adds exactly the `.Join` ticket's own charge. -/
theorem JoinEnqueueAt.agenda_step {before after : S} {work : candidates.JoinWork Key}
    {invalid : Error} {errorOf : producer.ProducerError → Error} {result : core.result.Result Unit Error}
    (effect : JoinEnqueueAt pending first allocated rowWork invalid errorOf before work result after) :
    AgendaStep pending first allocated rowWork before after := by
  rcases effect with ⟨_, rfl⟩ | ⟨owner, nextOwner, _, _, result, _, receipt, sameFirst, ownerRead, written⟩
  · exact .stable rfl rfl rfl (fun _ => rfl)
  cases result with
  | Ok done =>
    cases done
    exact AgendaStep.of_admission receipt sameFirst (by simp [workOwner, ownerRead])
      (fun table => by simpa [workOwner] using written table)
  | Err error =>
    have unchanged : pending after = pending before ∧ allocated after = allocated before ∧ nextOwner = some owner := by
      cases error <;> exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.1⟩
    obtain ⟨sameQueue, sameAllocated, sameOwner⟩ := unchanged
    refine .stable sameFirst sameAllocated sameQueue (fun table => ?_)
    by_cases owned : work.arrival.target = table
    · simpa [owned, sameOwner, ownerRead] using written table
    · simpa [owned] using written table

structure ArrivalAgendaAt {Row : Type} (native : candidates.ArrivalSink S Key Error)
    (pending : S → List (queue.Ticketed (producer.Work Job Publish Reduce Key)))
    (first allocated : S → U64) (rowWork : S → Usize → Nat) (rows : S → List Row)
    (invalid : Error) (errorOf : producer.ProducerError → Error) : Prop where
  index : ∀ state arrival key, native.index_row state arrival key
    ⦃ out => arrivalFrame pending first allocated rowWork state out.2 ∧ rows out.2 = rows state ⦄
  record : ∀ state target update due, native.record_admission state target update due
    ⦃ after => arrivalFrame pending first allocated rowWork state after ∧ rows after = rows state ⦄
  enqueue : ∀ state work, native.enqueue_pairs state work
    ⦃ (result, after) => JoinEnqueueAt pending first allocated rowWork invalid errorOf state work result after ∧
      rows after = rows state ⦄

theorem ArrivalAgendaAt.steps {Row : Type} {rows : S → List Row} {native : candidates.ArrivalSink S Key Error}
    {invalid : Error} {errorOf : producer.ProducerError → Error}
    (frames : ArrivalAgendaAt native pending first allocated rowWork rows invalid errorOf) :
    ArrivalStepsAt native (fun before after => AgendaStep pending first allocated rowWork before after ∧
      rows after = rows before) := by
  refine ⟨?_, ?_, ?_⟩
  · intro state arrival key
    exact WP.spec_mono (frames.index state arrival key) fun _ ⟨⟨front, allocation, queue, work⟩, sameRows⟩ =>
      ⟨.stable front allocation queue work, sameRows⟩
  · intro state target update due
    exact WP.spec_mono (frames.record state target update due) fun _ ⟨⟨front, allocation, queue, work⟩, sameRows⟩ =>
      ⟨.stable front allocation queue work, sameRows⟩
  · intro state work
    refine WP.spec_mono (frames.enqueue state work) ?_
    rintro ⟨result, after⟩ effect
    exact ⟨effect.1.agenda_step, effect.2⟩

end JoinAgenda

def selectedKey {Key : Type} [DecidableEq Key] (key : Option Key) (openKey : Key) : Option Key :=
  match key with
  | none => none
  | some head => if head = openKey then none else some head

def IndexedArrival {S Key : Type} (view : ArrivalView S Key)
    (state : S) (arrival : candidates.JoinArrival) (key : Option Key) (after : S) : Prop :=
  (match key with | none => after = state | some head => view.indexed state arrival head after) ∧
  view.pairs after = view.pairs state

def ArrivalQueued {S Key : Type} (view : ArrivalView S Key) (state : S)
    (arrival : candidates.JoinArrival) (key rigid : Option Key) (admission : candidates.Admission)
    (report : delivery.Arrival) (after : S) : Prop :=
  ∃ indexed recorded total,
    IndexedArrival view state arrival key indexed ∧
    view.recorded indexed arrival.target admission.update total recorded ∧
    total.val = (view.pairs state).val + admission.frozen.count.val ∧
    view.pairs after = total ∧
    view.seen after arrival.target = (admission.update.left_seen, admission.update.right_seen) ∧
    report.opposite_limit = admission.update.opposite_limit ∧ report.scheduled_pairs = admission.frozen.count ∧
    if admission.frozen.count = 0#usize then after = recorded else
      view.enqueued recorded ⟨arrival, admission.update.opposite_limit, rigid, admission.frozen⟩ after

private theorem selected_ne_open {Key : Type} [DecidableEq Key]
    {key : Option Key} {openKey head : Key} (selected : selectedKey key openKey = some head) :
    head ≠ openKey := by
  cases key with
  | none => simp [selectedKey] at selected
  | some key =>
    by_cases opens : key = openKey
    · simp [selectedKey, opens] at selected
    · have equal : key = head := by simpa [selectedKey, opens] using selected
      exact equal ▸ opens

/-- A live delivery captures the opposite reader counts and buckets once.
Every positive frozen count submits the exact cursor with its fixed two
sources and arrival position. -/
theorem admit_delivery_spec {S Key Error : Type} [DecidableEq Key]
    (copy : core.marker.Copy Key) (compare : core.cmp.PartialEq Key Key)
    (native : candidates.ArrivalSink S Key Error) (view : ArrivalView S Key) (law : ArrivalHostAt native view)
    {step : S → S → Prop} (frames : ArrivalStepsAt native step)
    (state : S) (arrival : candidates.JoinArrival) (key : Option Key) (openKey : Key) (invalid capacity : Error)
    (eqLaw : ∀ head, compare.ne head openKey ⦃ out => out = decide (head ≠ openKey) ⦄)
    (keys : List HeadKey) (decode : Key → HeadKey) (opened : decode openKey = .openSlot)
    (rigid : ∀ head, head ≠ openKey → decode head ≠ .openSlot)
    (length : (if arrival.left then (view.seen state arrival.target).2.val
      else (view.seen state arrival.target).1.val) = keys.length)
    (bucketLaw : ∀ head, head ≠ openKey →
      (view.buckets state arrival.target arrival.left head).1.val.map UScalar.val = bucketFor keys (decode head) ∧
      (view.buckets state arrival.target arrival.left head).2.val.map UScalar.val = bucketFor keys .openSlot) :
    let selected := selectedKey key openKey
    let captured := view.buckets state arrival.target arrival.left (selected.getD openKey)
    candidates.admit_delivery copy compare native state arrival key openKey invalid capacity ⦃ (result, after) =>
      Relation.ReflTransGen step state after ∧ (OnSuccess result fun report => ∃ admission,
        AdmissionAt arrival.left arrival.row (view.seen state arrival.target).1 (view.seen state arrival.target).2
          keys (decode (selected.getD openKey)) captured.1.val captured.2.val admission ∧
        ArrivalQueued view state arrival key selected admission report after) ⦄ := by
  dsimp only
  unfold candidates.admit_delivery
  have chooses : (match key with
      | none => ok none
      | some head => do
        let different ← compare.ne head openKey
        if different then ok key else ok none) ⦃ out => out = selectedKey key openKey ⦄ := by
    cases key with
    | none => exact (WP.spec_ok _).mpr rfl
    | some head =>
      step with eqLaw head as ⟨different, same⟩
      subst different
      by_cases opens : head = openKey <;> simp [selectedKey, opens, WP.spec_ok]
  step with chooses as ⟨selected, chosen⟩
  subst selected
  step with law.seen state arrival.target as ⟨lSeen, rSeen, readCounts⟩
  have leftExact : lSeen = (view.seen state arrival.target).1 := congrArg Prod.fst readCounts
  have rightExact : rSeen = (view.seen state arrival.target).2 := congrArg Prod.snd readCounts
  subst lSeen rSeen
  let selected := selectedKey key openKey
  let captured := view.buckets state arrival.target arrival.left (selected.getD openKey)
  have readWanted : (match selected with
      | none => ok candidates.Wanted.All
      | some head => do
        let (same, openRows) ← native.bucket_lengths state arrival.target arrival.left head
        ok (.Matching same openRows)) ⦃ wanted =>
      WantedAt keys captured.1 captured.2 (decode (selected.getD openKey)) wanted ⦄ := by
    cases picked : selected with
    | none =>
      simp only [captured, picked, Option.getD_none, opened, WP.spec_ok]
      exact .all
    | some head =>
      have nonOpen := selected_ne_open (show selectedKey key openKey = some head from picked)
      obtain ⟨same, openRows⟩ := bucketLaw head nonOpen
      simp only [captured, picked, Option.getD_some]
      refine WP.spec_bind (law.buckets state arrival.target arrival.left head) ?_
      rintro ⟨sameLen, openLen⟩ exactLengths
      have sameExact : sameLen = (view.buckets state arrival.target arrival.left head).1.len :=
        congrArg Prod.fst exactLengths
      have openExact : openLen = (view.buckets state arrival.target arrival.left head).2.len :=
        congrArg Prod.snd exactLengths
      subst sameLen openLen
      exact (WP.spec_ok _).mpr (.matching (decode head) (rigid head nonOpen) same openRows)
  step with readWanted as ⟨wanted, reads⟩
  step with admit_spec arrival.left arrival.row (view.seen state arrival.target).1 (view.seen state arrival.target).2
    keys _ captured.1 captured.2 wanted reads length as ⟨admission, capturedReceipt⟩
  cases admission with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    exact Relation.ReflTransGen.refl
  | some admitted =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    have indexRow : (match key with
        | none => ok (state, core.result.Result.Ok ())
        | some head => do
          let (result, indexed) ← native.index_row state arrival head
          ok (indexed, result)) ⦃ (indexed, result) =>
        Relation.ReflTransGen step state indexed ∧ (OnSuccess result fun _ => IndexedArrival view state arrival key indexed) ⦄ := by
      cases key with
      | none => exact (WP.spec_ok _).mpr ⟨.refl, rfl, rfl⟩
      | some head =>
        step with WP.spec_and (frames.index state arrival head) (law.index state arrival head) as
          ⟨result, indexed, indexStep, actual⟩
        exact ⟨Relation.ReflTransGen.single indexStep, by cases result <;> exact actual⟩
    step with indexRow as ⟨indexed, status, indexTrace, indexedAt⟩
    cases status with
    | Err error =>
      simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess] using indexTrace
    | Ok done =>
      simp only [Std.bind_ok]
      step with law.pairs indexed as ⟨debt, readDebt⟩
      subst debt
      simp only [lift, Std.bind_ok]
      have sum := Usize.checked_add_bv_spec (view.pairs indexed) admitted.frozen.count
      cases added : (view.pairs indexed).checked_add admitted.frozen.count with
      | none =>
        simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess] using indexTrace
      | some total =>
        rw [added] at sum
        have counted : total.val = (view.pairs state).val + admitted.frozen.count.val :=
          (congrArg UScalar.val indexedAt.2) ▸ sum.2.1
        simp only [Std.bind_ok]
        step with WP.spec_and (frames.record indexed arrival.target admitted.update total)
          (law.record indexed arrival.target admitted.update total) as ⟨recorded, recordStep, wrote, seen, pairs⟩
        have recordTrace := indexTrace.tail recordStep
        by_cases zero : admitted.frozen.count = 0#usize
        · have empty : (admitted.frozen.count != 0#usize) = false := by simp [zero]
          simp only [empty, Bool.false_eq_true, ite_false, WP.spec_ok, OnSuccess]
          refine ⟨recordTrace, admitted, capturedReceipt, indexed, recorded, total, indexedAt, wrote, counted,
            pairs, seen, rfl, rfl, ?_⟩
          simp [zero]
        · have positive : (admitted.frozen.count != 0#usize) = true := bne_iff_ne.mpr zero
          simp only [positive, ite_true]
          let job : candidates.JoinWork Key := ⟨arrival, admitted.update.opposite_limit, selected, admitted.frozen⟩
          step with WP.spec_and (frames.enqueue recorded job) (law.enqueue recorded job)
            as ⟨result, after, enqueueStep, scheduled⟩
          have finalTrace := recordTrace.tail enqueueStep
          cases result with
          | Err error =>
            simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess] using finalTrace
          | Ok done =>
            simp only [Std.bind_ok, WP.spec_ok, OnSuccess]
            refine ⟨finalTrace, admitted, capturedReceipt, indexed, recorded, total, indexedAt, wrote, counted,
              scheduled.2.2.trans pairs, scheduled.2.1.trans seen, rfl, rfl, ?_⟩
            simpa only [ite_eq_right zero] using scheduled.1

/-- The Engine reads the installed pair and chooses its direction before
entering native admission. An invalid target or a mismatched source
cannot change the agenda. -/
theorem arrive_steps_spec {S Key Error : Type} {step : S → S → Prop}
    (copy : core.marker.Copy Key) (compare : core.cmp.PartialEq Key Key)
    (native : candidates.ArrivalSink S Key Error) (state : S)
    (target : Usize) (arrived : candidates.RowId) (left : Bool)
    (registered : Option (completion.Input × completion.Input))
    (key : Option Key) (openKey : Key) (invalid capacity : Error)
    (call : Result (core.result.Result delivery.Arrival Error × S))
    (actual : call = match registered with
      | none => ok (.Err invalid, state)
      | some inputs =>
        let own := if left then inputs.1 else inputs.2
        let opposite := if left then inputs.2 else inputs.1
        if arrived.node = own.source then
          candidates.admit_delivery copy compare native state
            ⟨target, arrived.node, opposite.source, arrived.index, left⟩ key openKey invalid capacity
        else ok (.Err invalid, state))
    (admitted : ∀ inputs, registered = some inputs →
      let own := if left then inputs.1 else inputs.2
      let opposite := if left then inputs.2 else inputs.1
      arrived.node = own.source →
      candidates.admit_delivery copy compare native state
        ⟨target, arrived.node, opposite.source, arrived.index, left⟩ key openKey invalid capacity
        ⦃ out => Relation.ReflTransGen step state out.2 ⦄) :
    call ⦃ out => Relation.ReflTransGen step state out.2 ⦄ := by
  rw [actual]
  cases inputs : registered with
  | none => exact (WP.spec_ok _).mpr .refl
  | some pair =>
    by_cases valid : arrived.node = (if left then pair.1 else pair.2).source
    · simpa only [ite_eq_left valid] using admitted pair inputs valid
    · simpa only [ite_eq_right valid] using
        (show (ok (.Err invalid, state) : Result (core.result.Result delivery.Arrival Error × S))
          ⦃ out => Relation.ReflTransGen step state out.2 ⦄ from (WP.spec_ok _).mpr .refl)

/-- Account for the complete joined delivery, including native failures
after indexing or after the admitted pair count has been written. -/
theorem arrive_agenda_spec {S Job Publish Reduce Key Error Row : Type} [DecidableEq Key]
    {pending : S → List (queue.Ticketed (producer.Work Job Publish Reduce Key))}
    {first allocated : S → U64} {rowWork : S → Usize → Nat} {rows : S → List Row}
    (copy : core.marker.Copy Key) (compare : core.cmp.PartialEq Key Key)
    (native : candidates.ArrivalSink S Key Error) (view : ArrivalView S Key)
    (law : ArrivalHostAt native view) (state : S) (target : Usize) (arrived : candidates.RowId)
    (left : Bool) (registered : Option (completion.Input × completion.Input))
    (key : Option Key) (openKey : Key) (invalid capacity : Error) (errorOf : producer.ProducerError → Error)
    (agenda : ArrivalAgendaAt native pending first allocated rowWork rows invalid errorOf)
    (call : Result (core.result.Result delivery.Arrival Error × S))
    (actual : call = match registered with
      | none => ok (.Err invalid, state)
      | some inputs =>
        let own := if left then inputs.1 else inputs.2
        let opposite := if left then inputs.2 else inputs.1
        if arrived.node = own.source then
          candidates.admit_delivery copy compare native state
            ⟨target, arrived.node, opposite.source, arrived.index, left⟩ key openKey invalid capacity
        else ok (.Err invalid, state))
    (eqLaw : ∀ head, compare.ne head openKey ⦃ out => out = decide (head ≠ openKey) ⦄)
    (keys : List HeadKey) (decode : Key → HeadKey) (opened : decode openKey = .openSlot)
    (rigid : ∀ head, head ≠ openKey → decode head ≠ .openSlot)
    (observations : ∀ inputs, registered = some inputs →
      arrived.node = (if left then inputs.1 else inputs.2).source →
      ((if left then (view.seen state target).2.val else (view.seen state target).1.val) = keys.length) ∧
      ∀ head, head ≠ openKey →
        (view.buckets state target left head).1.val.map UScalar.val = bucketFor keys (decode head) ∧
        (view.buckets state target left head).2.val.map UScalar.val = bucketFor keys .openSlot) :
    call ⦃ out => Relation.ReflTransGen (RuntimeRelay.AgendaStep pending first allocated rowWork) state out.2 ∧
      rows out.2 = rows state ⦄ := by
  have steps := arrive_steps_spec copy compare native state target arrived left registered key openKey invalid capacity
    call actual (step := fun before after => RuntimeRelay.AgendaStep pending first allocated rowWork before after ∧
      rows after = rows before) (by
    intro inputs stored
    dsimp only
    intro valid
    obtain ⟨length, buckets⟩ := observations inputs stored valid
    refine WP.spec_mono (admit_delivery_spec copy compare native view law agenda.steps state
      ⟨target, arrived.node, (if left then inputs.2 else inputs.1).source, arrived.index, left⟩
      key openKey invalid capacity eqLaw keys decode opened rigid length buckets) ?_
    exact fun _ outcome => outcome.1)
  refine WP.spec_mono steps ?_
  rintro ⟨_, after⟩ trace
  change Relation.ReflTransGen (fun before after =>
    RuntimeRelay.AgendaStep pending first allocated rowWork before after ∧ rows after = rows before) state after at trace
  induction trace with
  | refl => exact ⟨.refl, rfl⟩
  | tail _ current kept => exact ⟨kept.1.tail current.1, current.2.trans kept.2⟩

/-- Compatibility at the crossing forces a positive frozen count and
identifies the work queued by the same live admission. -/
theorem ArrivalQueued.enqueued_pair {S Key : Type} {view : ArrivalView S Key} {state after : S}
    {arrival : candidates.JoinArrival} {key selected : Option Key} {admitted : candidates.Admission}
    {report : delivery.Arrival} (queued : ArrivalQueued view state arrival key selected admitted report after)
    {keys : List HeadKey} {head : HeadKey} {same openRows : List Usize}
    (admission : AdmissionAt arrival.left arrival.row (view.seen state arrival.target).1
      (view.seen state arrival.target).2 keys head same openRows admitted)
    {i j : Nat} (crossed : Enters ((view.seen state arrival.target).1.val, (view.seen state arrival.target).2.val)
      (admitted.update.left_seen.val, admitted.update.right_seen.val) i j)
    (compatible : Eligible keys head (if arrival.left then j else i)) :
    ∃ recorded, view.enqueued recorded ⟨arrival, admitted.update.opposite_limit, selected, admitted.frozen⟩ after ∧
      PairAt arrival.left arrival.row (remaining same openRows admitted.frozen.cursor) i j := by
  have included := (admission.frozen.exact _).mpr compatible
  have count : 0 < admitted.frozen.count.val := admission.frozen.count ▸ List.length_pos_of_mem included
  have nonzero : admitted.frozen.count ≠ 0#usize := by
    intro zero
    simp [zero] at count
  obtain ⟨_, recorded, _, _, _, _, _, _, _, _, committed⟩ := queued
  exact ⟨recorded, by simpa only [ite_eq_right nonzero] using committed,
    (admission.owns i j).mpr ⟨crossed, compatible⟩⟩

/-- A pair captured by the extracted admission has exactly one owner
event. The two positions remain separate for a self-join on one producer
and for a reader catching up to an already published prefix. -/
theorem unique_compatible_owner (counts : Nat → Prefix) (fuel i j : Nat)
    (compatible : Prop) (owns : Nat → Prop)
    (begins : counts 0 = (0, 0))
    (grows : ∀ a b, a ≤ b → (counts a).1 ≤ (counts b).1 ∧ (counts a).2 ≤ (counts b).2)
    (visible : Available (counts fuel) i j) (compatiblePair : compatible)
    (routing : ∀ event < fuel, owns event ↔ Enters (counts event) (counts (event + 1)) i j ∧ compatible) :
    ∃ event, (event < fuel ∧ owns event) ∧ ∀ other < fuel, owns other → other = event := by
  obtain ⟨event, ⟨within, enters⟩, once⟩ := unique_arrival counts fuel i j begins grows visible
  refine ⟨event, ⟨within, (routing event within).mpr ⟨enters, compatiblePair⟩⟩, ?_⟩
  intro other before selected
  exact once other before ((routing other before).mp selected).1

end RwLogVerified.RuntimeJoinIndex
