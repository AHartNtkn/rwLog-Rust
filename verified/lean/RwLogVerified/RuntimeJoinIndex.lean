import RwLogVerified.RuntimeJoinCursor
import RwLogVerified.RuntimeAgenda
import RwLogVerified.Runtime.Term.Views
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
