import RwLogVerified.FamilyCardinality
import RwLogVerified.FamilyGate

/-! Resumable cardinality and emptiness observations on the public family view. -/
namespace RwLogVerified.FamilyCount

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open FamilyCertificate (Keyed pairs)
open FamilyCardinality (Summarizes)
open family_cardinality (Cardinality FamilyCount)

structure CircuitAt (scope : ground.Scope) (tape : source.SourceTape) (M : Interp)
    (spell : Nat → Sym) (decode : Nat → GTerm) (claim : family.FamilyClaim) : Prop where
  injective : Function.Injective decode
  tables : ∀ snapshot, claim.table = some snapshot → TableScan.DerivationsAt scope snapshot
  keys : ∀ (id : Usize) entry, claim.entries.val[id.val]? = some entry →
    Keyed decode entry.keys (pairs tape M spell decode claim.table claim.entries.val id.val)

def CountsAt (tape : source.SourceTape) (M : Interp) (spell : Nat → Sym) (decode : Nat → GTerm)
    (claim : family.FamilyClaim) (sizes : List Cardinality) : Prop :=
  ∀ (id : Usize) size, sizes[id.val]? = some size →
    Summarizes (pairs tape M spell decode claim.table claim.entries.val id.val) size

/-- Cached counts retain the outcome of the native step on the earlier
previous. Indexed enumeration reuses the same child sizes. -/
def ComputedAt (claim : family.FamilyClaim) (sizes : List Cardinality) : Prop :=
  ∀ index size, sizes[index]? = some size →
    ∃ (entry : family.ClaimEntry) (previous : Slice Cardinality),
      claim.entries.val[index]? = some entry ∧ previous.val = sizes.take index ∧
      family_cardinality.size_at claim previous entry.node = .ok size

structure Ready (scope : ground.Scope) (tape : source.SourceTape) (M : Interp)
    (spell : Nat → Sym) (decode : Nat → GTerm) (cursor : FamilyCount) : Prop where
  circuit : CircuitAt scope tape M spell decode cursor.claim
  root : cursor.root.val < cursor.claim.entries.val.length
  progress : cursor.sizes.val.length ≤ cursor.root.val + 1
  counts : CountsAt tape M spell decode cursor.claim cursor.sizes.val
  computed : ComputedAt cursor.claim cursor.sizes.val

private theorem push_count {tape : source.SourceTape} {M : Interp} {spell : Nat → Sym}
    {decode : Nat → GTerm} {claim : family.FamilyClaim} {sizes : List Cardinality}
    {next : Cardinality} (prior : CountsAt tape M spell decode claim sizes)
    (added : Summarizes (pairs tape M spell decode claim.table claim.entries.val sizes.length) next) :
    CountsAt tape M spell decode claim (sizes ++ [next]) := by
  intro id size read
  by_cases old : id.val < sizes.length
  · rw [List.getElem?_append_left old] at read
    exact prior id size read
  · have inside := (List.getElem?_eq_some_iff.mp read).choose
    have atEnd : id.val = sizes.length := by simp at inside; omega
    rw [List.getElem?_append_right (by omega), atEnd, Nat.sub_self] at read
    have same : next = size := Option.some.inj read
    simpa only [atEnd, ← same] using added

private theorem push_computed {claim : family.FamilyClaim} {sizes : List Cardinality}
    {previous : Slice Cardinality} {entry : family.ClaimEntry} {next : Cardinality}
    (prior : ComputedAt claim sizes) (known : previous.val = sizes)
    (stored : claim.entries.val[sizes.length]? = some entry)
    (computed : family_cardinality.size_at claim previous entry.node = .ok next) :
    ComputedAt claim (sizes ++ [next]) := by
  intro index size read
  by_cases old : index < sizes.length
  · rw [List.getElem?_append_left old] at read
    rw [List.take_append_of_le_length old.le]
    exact prior index size read
  · have inside := (List.getElem?_eq_some_iff.mp read).choose
    have atEnd : index = sizes.length := by simp at inside; omega
    rw [List.getElem?_append_right (by omega), atEnd, Nat.sub_self] at read
    obtain rfl := Option.some.inj read
    rw [atEnd, List.take_append_length]
    exact ⟨entry, previous, stored, known, computed⟩

private theorem run_counts {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim finalClaim : family.FamilyClaim}
    {root finalRoot : Usize} {sizes finalSizes : alloc.vec.Vec Cardinality} {work : Usize}
    (verified : CircuitAt scope tape M spell decode claim)
    (inRange : root.val < claim.entries.val.length)
    (progress : sizes.val.length ≤ root.val + 1)
    (counts : CountsAt tape M spell decode claim sizes.val)
    (computed : ComputedAt claim sizes.val)
    (ran : FamilyCount.advance_loop claim root sizes work = .ok (finalClaim, finalRoot, finalSizes)) :
    finalClaim = claim ∧ finalRoot = root ∧
      finalSizes.val.length = min (root.val + 1) (sizes.val.length + work.val) ∧
      CountsAt tape M spell decode claim finalSizes.val ∧ ComputedAt claim finalSizes.val := by
  generalize remaining : work.val = credits
  induction credits using Nat.strong_induction_on generalizing root sizes work with
  | h credits ih =>
    unfold FamilyCount.advance_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, tickAt, tail⟩ := returnedBind ran
    have unchanged (stopped : tick = .done (claim, root, sizes))
        (settled : sizes.val.length = min (root.val + 1) (sizes.val.length + credits)) :
        finalClaim = claim ∧ finalRoot = root ∧
          finalSizes.val.length = min (root.val + 1) (sizes.val.length + credits) ∧
          CountsAt tape M spell decode claim finalSizes.val ∧ ComputedAt claim finalSizes.val := by
      rw [stopped] at tail
      have same : (finalClaim, finalRoot, finalSizes) = (claim, root, sizes) :=
        (Result.ok_injective tail).symm
      obtain ⟨first, second, third⟩ := by simpa only [Prod.mk.injEq] using same
      exact ⟨first, second, third.symm ▸ settled, third.symm ▸ counts, third.symm ▸ computed⟩
    change FamilyCount.advance_loop.body claim root sizes work = .ok tick at tickAt
    unfold FamilyCount.advance_loop.body at tickAt
    dsimp only at tickAt
    split at tickAt
    · rename_i available
      split at tickAt
      · rename_i pending
        obtain ⟨entry, read, classified⟩ := returnedBind tickAt
        obtain ⟨size, saw, saved⟩ := returnedBind classified
        obtain ⟨expanded, written, moving⟩ := returnedBind saved
        obtain ⟨left, charged, returned⟩ := returnedBind moving
        obtain rfl := (Result.ok_injective returned).symm
        have append := DirectReference.vec_push_result written
        have decrement := UScalar.sub_equiv work 1#usize
        rw [charged] at decrement
        have leftAt : left.val + 1 = work.val := decrement.2.1.symm
        have last : expanded.val.length = sizes.val.length + 1 := by simp [append]
        have found : claim.entries.val[sizes.val.length]? = some entry := TableScan.row_read read
        have decided := FamilyCardinality.size_at_exact verified.injective verified.tables verified.keys
          (by simpa only [CountsAt, Runtime.Term.deref_list] using counts)
          (by simpa only [Runtime.Term.deref_list] using found) saw
        have maintained : CountsAt tape M spell decode claim expanded.val := by
          rw [append]
          exact push_count counts (by simpa only [Runtime.Term.deref_list] using decided)
        have history : ComputedAt claim expanded.val := by
          rw [append]
          exact push_computed computed (Runtime.Term.deref_list sizes) found saw
        obtain ⟨sameClaim, sameRoot, paid, correct, computation⟩ := ih left.val (by omega) inRange
          (by scalar_tac) maintained history tail rfl
        exact ⟨sameClaim, sameRoot, by rw [paid, last]; congr 1; omega, correct, computation⟩
      · exact unchanged (Result.ok_injective tickAt).symm (by scalar_tac)
    · exact unchanged (Result.ok_injective tickAt).symm (by scalar_tac)

/-- Each credit processes one circuit entry until the requested family is
settled. Every returned count denotes the number of distinct pairs. -/
theorem advance_exact {scope : ground.Scope} {tape : source.SourceTape} {M : Interp}
    {spell : Nat → Sym} {decode : Nat → GTerm} {before after : FamilyCount}
    {work : Usize} {out : Option Cardinality}
    (ready : Ready scope tape M spell decode before)
    (ran : before.advance work = .ok (out, after)) :
    Ready scope tape M spell decode after ∧ after.claim = before.claim ∧ after.root = before.root ∧
      after.sizes.val.length = min (before.root.val + 1) (before.sizes.val.length + work.val) ∧
      out = after.sizes.val[after.root.val]? ∧
      (∀ size, out = some size →
        Summarizes (pairs tape M spell decode before.claim.table before.claim.entries.val before.root.val) size) := by
  unfold FamilyCount.advance at ran
  obtain ⟨⟨claim, root, sizes⟩, executed, returned⟩ := returnedBind ran
  obtain ⟨rfl, rfl, budget, counts, computed⟩ :=
    run_counts ready.circuit ready.root ready.progress ready.counts ready.computed executed
  simp only [TableScan.read_vec, bind_ok] at returned
  let settled : FamilyCount := ⟨before.claim, before.root, sizes⟩
  change (match sizes.val[before.root.val]? with
    | none => ok ((none : Option Cardinality), settled)
    | some _ => ok (sizes.val[before.root.val]?, settled)) =
      .ok (out, after) at returned
  have results : out = sizes.val[before.root.val]? ∧ after = ⟨before.claim, before.root, sizes⟩ := by
    cases slot : sizes.val[before.root.val]? <;>
      exact Prod.mk.inj (Result.ok_injective (by simpa only [slot] using returned.symm))
  obtain ⟨h, rfl⟩ := results
  exact ⟨⟨ready.circuit, ready.root, by rw [budget]; exact Nat.min_le_left _ _, counts, computed⟩, rfl, rfl, budget, h,
    fun size stored => counts before.root size (h.symm.trans stored)⟩

private theorem ready_from_selected {scope : ground.Scope} {tape : source.SourceTape}
    {M : Interp} {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim}
    {state : query.Query} {id localId : Usize} {cursor : FamilyCount}
    (selected : state.family_at id = .ok (some (claim, localId)))
    (verified : CircuitAt scope tape M spell decode claim)
    (ran : state.cardinality id = .ok (some cursor)) :
    cursor.claim = claim ∧ cursor.root = localId ∧ Ready scope tape M spell decode cursor := by
  simp only [query.Query.cardinality, selected, bind_ok] at ran
  change FamilyCount.new claim localId = .ok (some cursor) at ran
  change (if localId ≥ claim.entries.len then ok none
    else ok (some ⟨claim, localId, alloc.vec.Vec.new Cardinality⟩)) = .ok (some cursor) at ran
  split at ran
  · simp at ran
  · rename_i fits
    obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
    exact ⟨rfl, rfl, ⟨verified, by scalar_tac, Nat.zero_le _,
      by intro _ _ impossible; simp at impossible, by intro _ _ impossible; simp at impossible⟩⟩

theorem public_start_exact {started after : query.Query} {credits : Nat} {tape : source.SourceTape}
    {spell : Nat → Sym} {decode : Nat → GTerm} {program : SourceCertificate.RawProgram}
    {root : SourceCertificate.RawExpr} {cursor : FamilyCount} {claim : family.FamilyClaim}
    {exact : query.PublishedFamily} {id : Usize}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (sourceAt : SourceCertificate.SourceAt program root tape)
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell decode
      (DirectReference.sourceProgram program).sorts)
    (bodies : tape.bodies.val = (FamilyGate.scopeOf started).input.bodies.val)
    (published : after.exact = some exact) (stored : after.family = some claim)
    (bound : id.val < after.protected.reference.input.instructions.val.length)
    (ran : after.cardinality id = .ok (some cursor)) :
    cursor.claim = claim ∧ cursor.root = id ∧ Ready (FamilyGate.scopeOf started) tape
      (DirectReference.sourceProgram program).sorts.interp spell decode cursor := by
  obtain ⟨_, certified, _, _⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  have checked := certified claim stored
  refine ready_from_selected (FamilyGate.exact_family_at published stored bound)
    ⟨groundAt.key_injective, ?_, ?_⟩ ran
  · intro snapshot held
    exact (FamilyCertificate.checked_table checked held).toDerivationsAt
  · intro child entry found
    exact FamilyCertificate.checked_keyed sourceAt groundAt bodies checked found

theorem public_root_start {started after : query.Query} {credits : Nat} {tape : source.SourceTape}
    {spell : Nat → Sym} {decode : Nat → GTerm} {program : SourceCertificate.RawProgram}
    {root : SourceCertificate.RawExpr} {cursor : FamilyCount} {exact : query.PublishedFamily}
    (trace : FamilyGate.Run started credits after)
    (noFamily : started.family = none) (unpublished : started.exact = none)
    (noAdmission : started.admission = none) (emptyPartial : started.partial.val = [])
    (sourceAt : SourceCertificate.SourceAt program root tape)
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf started) spell decode
      (DirectReference.sourceProgram program).sorts)
    (automaton : GroundAutomaton.AutomatonAt tape (FamilyGate.scopeOf started).automaton spell
      (DirectReference.sourceProgram program).sorts)
    (bodies : tape.bodies.val = (FamilyGate.scopeOf started).input.bodies.val)
    (rootAt : (FamilyGate.scopeOf started).input.root = tape.root)
    (published : after.exact = some exact) (ran : after.cardinality exact.root = .ok (some cursor)) :
    Ready (FamilyGate.scopeOf started) tape (DirectReference.sourceProgram program).sorts.interp spell decode cursor ∧
      pairs tape (DirectReference.sourceProgram program).sorts.interp spell decode cursor.claim.table
        cursor.claim.entries.val cursor.root.val =
        (DirectReference.sourceProgram program).pairs (SourceCertificate.sourceRel root) := by
  obtain ⟨scopeAt, certified, _, exposed⟩ := trace.protected_service noFamily unpublished noAdmission emptyPartial
  obtain ⟨claim, stored, last, _, _⟩ := exposed exact published
  have verified := certified claim stored
  have width := FamilyCertificate.checked_size verified
  rw [← scopeAt] at width
  have bound : exact.root.val < after.protected.reference.input.instructions.val.length := by
    change claim.entries.val.length ≤ after.protected.reference.input.instructions.val.length at width
    omega
  obtain ⟨sameClaim, sameRoot, ready⟩ := public_start_exact trace noFamily unpublished noAdmission emptyPartial
    sourceAt groundAt bodies published stored bound ran
  obtain ⟨finalId, finalAt, exactPairs, _⟩ := FamilyCertificate.check_exact sourceAt groundAt automaton bodies rootAt verified
  have terminal : finalId = exact.root.val := by omega
  rw [sameClaim, sameRoot, ← terminal]
  exact ⟨ready, exactPairs⟩

theorem public_start_partial {state : query.Query} {tape : source.SourceTape} {S : Sorts}
    {spell : Nat → Sym} {decode : Nat → GTerm} {claim : family.FamilyClaim} {slot : Nat}
    {id : Usize} {cursor : FamilyCount}
    (groundAt : GroundCertificate.ScopeAt tape (FamilyGate.scopeOf state) spell decode S)
    (checked : PartialAdmission.PartialAt (FamilyGate.scopeOf state) claim)
    (stored : state.partial.val[slot]? = some claim)
    (positive : 0 < state.protected.reference.input.instructions.val.length)
    (encoded : id.val = (slot + 1) * state.protected.reference.input.instructions.val.length)
    (ran : state.cardinality id = .ok (some cursor)) :
    cursor.claim = claim ∧ cursor.root = 0#usize ∧
      Ready (FamilyGate.scopeOf state) tape S.interp spell decode cursor := by
  refine ready_from_selected (FamilyGate.partial_family_at stored positive encoded)
    ⟨groundAt.key_injective, ?_, ?_⟩ ran
  · intro snapshot held
    obtain ⟨_, actual, rowsAt, _, _⟩ := checked.table
    exact Option.some.inj (actual.symm.trans held) ▸ rowsAt
  · intro child entry found
    rw [checked.entries] at found
    cases index : child.val with
    | zero =>
      have h : entry = PartialAdmission.rootEntry (FamilyGate.scopeOf state).input.root := by
        simpa [index] using found.symm
      subst entry
      simp [Keyed, FamilyCertificate.KeyAt, PartialAdmission.rootEntry]
    | succ nth => simp [index] at found

theorem emptiness_exact {relation : PRel} {size : Cardinality} {out : Bool}
    (verified : Summarizes relation size) (ran : size.is_empty = .ok (some out)) :
    out = true ↔ relation = ∅ := by
  cases size with
  | Unknown => simp [Cardinality.is_empty] at ran
  | Infinite =>
    obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
    have nonempty : relation ≠ ∅ := by
      intro empty
      simp [Summarizes, empty] at verified
    simp [nonempty]
  | Finite count =>
    obtain rfl := (Option.some.inj (Result.ok_injective ran)).symm
    change relation.encard = (count.val : ENat) at verified
    have zeroAt : count = 0#u128 ↔ (count.val : ENat) = 0 := by
      constructor
      · rintro rfl
        rfl
      · intro h
        apply UScalar.eq_of_val_eq
        simpa using h
    rw [decide_eq_true_eq, zeroAt, ← verified, Set.encard_eq_zero]

end RwLogVerified.FamilyCount
