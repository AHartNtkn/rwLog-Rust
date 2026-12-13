import RwLogVerified.SpanGuards

/-! A checked hidden-slot witness belongs to every sort required of that slot. -/
namespace RwLogVerified.SpanGuardDomains

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open SpanEndpoints (PatternAt)
open SpanGuards (ScanAt ScanStep metered_loop metered_scan next_scan spend_exact stop_scan)
open span_match (PatternArena)

theorem hidden_requirement_at {pattern tape scope spell key S stateAt handle pat slot column}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : PatternAt tape spell pattern handle pat)
    (ran : span_match.hidden_requirement scope.automaton pattern handle = .ok (some (slot, column))) :
    ∃ (code : Usize) (label : Sym), tape.symbols.val[code.val]? = some label ∧
      ground.sort_column scope.automaton code = .ok (some column) ∧
      pat = (Term.sym label).app (.var slot.val) := by
  unfold span_match.hidden_requirement at ran
  obtain ⟨required, recognized, done⟩ := returnedBind ran
  cases required with
  | none => simp at done
  | some required =>
    obtain ⟨argument, advertised⟩ := required
    obtain ⟨code, label, _, argAt, spelling, columnAt, shape⟩ :=
      SpanGuards.sort_requirement_at known model typed recognized
    obtain ⟨node, read, head⟩ := SpanEndpoints.pattern_head known argAt
    obtain ⟨actual, observed, done⟩ := returnedBind done
    obtain rfl := Result.ok_injective (observed.symm.trans read)
    cases head with
    | var foundSlot =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective done))
      exact ⟨code, label, spelling, columnAt, shape⟩
    | sym _ | app _ _ => simp at done

private def SupportsFrom (automaton : ground.Automaton) (pattern : PatternArena) (guards : Slice Usize)
    (first endPos slot state : Usize) : Prop :=
  ∀ (i handle column : Usize), first.val ≤ i.val → i.val < endPos.val →
    guards.val[i.val]? = some handle →
    span_match.hidden_requirement automaton pattern handle = .ok (some (slot, column)) →
    ground.column_member automaton column state = .ok (some true)

/-- Every recognized sort on the slot accepts the selected automaton state. -/
def Supports (automaton : ground.Automaton) (pattern : PatternArena) (guards : Slice Usize)
    (window : source.Window) (slot state : Usize) : Prop :=
  SupportsFrom automaton pattern guards window.first window.end slot state

theorem supports_hidden_state_checked {automaton : ground.Automaton} {pattern : PatternArena}
    {guards : Slice Usize} {window : source.Window} {slot state fuel left : Usize} {out : Option Bool}
    (ran : span_match.supports_hidden_state automaton pattern guards window slot state fuel = .ok (out, left)) :
    left.val ≤ fuel.val ∧
      ((out = some true → Supports automaton pattern guards window slot state) ∧
       (out = some false → ¬ Supports automaton pattern guards window slot state)) := by
  let meaning (i : Usize) (verdict : Option Bool) :=
    (verdict = some true → SupportsFrom automaton pattern guards i window.end slot state) ∧
    (verdict = some false → ¬ SupportsFrom automaton pattern guards i window.end slot state)
  unfold span_match.supports_hidden_state span_match.supports_hidden_state_loop at ran
  suffices checked : ScanAt meaning (fuel, window.first) (out, left) from checked
  refine metered_scan (valid := fun _ => True) ?_ trivial ran
  rintro ⟨start, i⟩ _ event executed
  simp only [span_match.supports_hidden_state_loop.body] at executed
  split at executed
  · obtain ⟨⟨paid, balance⟩, charge, working⟩ := returnedBind executed
    have used := spend_exact charge
    cases paid with
    | false => exact stop_scan used.1 (by simp [meaning]) working
    | true =>
      obtain ⟨handle, read, working⟩ := returnedBind working
      obtain ⟨requirement, recognized, working⟩ := returnedBind working
      have advance
          (current : ∀ column, span_match.hidden_requirement automaton pattern handle = .ok (some (slot, column)) →
            ground.column_member automaton column state = .ok (some true))
          (stepped : (do let next ← i + 1#usize; ok (cont (balance, next))) = .ok event) :
          ScanStep (fun _ => True) meaning (start, i) event := by
        refine next_scan (used.2 rfl) (by intros; trivial) ?_ stepped
        intro next added verdict later
        change next.val = i.val + 1 at added
        constructor
        · intro accepted j guard column fromStart beforeEnd loaded requires
          change i.val ≤ j.val at fromStart
          have indexed := TableScan.row_read read
          by_cases same : j = i
          · subst j
            obtain rfl := Option.some.inj (loaded.symm.trans indexed)
            exact current column requires
          · have different : j.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq)
            exact later.1 accepted j guard column (by omega) beforeEnd loaded requires
        · intro rejected supported
          apply later.2 rejected
          intro j guard column fromNext beforeEnd loaded requires
          change next.val ≤ j.val at fromNext
          have fromCurrent : i.val ≤ j.val := by omega
          exact supported j guard column fromCurrent beforeEnd loaded requires
      cases requirement with
      | none =>
        refine advance ?_ working
        intro column requires
        rw [recognized] at requires
        cases Result.ok_injective requires
      | some requirement =>
        obtain ⟨guarded, column⟩ := requirement
        change (if guarded = slot then _ else _) = Result.ok event at working
        by_cases same : guarded = slot
        · subst guarded
          rw [ite_eq_left (show slot = slot from rfl)] at working
          obtain ⟨bit, found, working⟩ := returnedBind working
          cases bit with
          | none => exact stop_scan used.1 (by simp [meaning]) working
          | some bit =>
            cases bit with
            | false =>
              refine stop_scan used.1 ⟨by simp, ?_⟩ working
              intro _ supported
              have accepts := supported i handle column le_rfl (by assumption) (TableScan.row_read read) recognized
              exact Bool.false_ne_true (Option.some.inj (Result.ok_injective (found.symm.trans accepts)))
            | true =>
              refine advance ?_ working
              intro wanted requires
              obtain rfl := (Prod.mk.inj (Option.some.inj (Result.ok_injective (recognized.symm.trans requires)))).2
              exact found
        · rw [ite_eq_right same] at working
          refine advance ?_ working
          intro wanted requires
          exact (same (Prod.mk.inj (Option.some.inj (Result.ok_injective (recognized.symm.trans requires)))).1).elim
  · rename_i outside
    refine stop_scan le_rfl ⟨?_, by simp⟩ executed
    intro _ j _ _ fromStart beforeEnd _ _
    exact (outside (fromStart.trans_lt beforeEnd)).elim

/-- The search chooses the least state that satisfies every recognized sort on the slot. -/
def Chosen (automaton : ground.Automaton) (pattern : PatternArena) (guards : Slice Usize)
    (window : source.Window) (slot state : Usize) : Prop :=
  state.val < automaton.width.val ∧ Supports automaton pattern guards window slot state ∧
    ∀ earlier : Usize, earlier.val < state.val → ¬ Supports automaton pattern guards window slot earlier

theorem Chosen.unique {automaton : ground.Automaton} {pattern : PatternArena}
    {guards : Slice Usize} {window : source.Window} {slot a b : Usize}
    (first : Chosen automaton pattern guards window slot a)
    (second : Chosen automaton pattern guards window slot b) : a = b := by
  apply UScalar.eq_of_val_eq
  rcases lt_trichotomy a.val b.val with earlier | same | later
  · exact (second.2.2 a earlier first.2.1).elim
  · exact same
  · exact (first.2.2 b later second.2.1).elim

theorem hidden_state_from_checked {automaton : ground.Automaton} {pattern : PatternArena}
    {guards : Slice Usize} {window : source.Window} {slot first fuel left : Usize} {out : Option Usize}
    (ran : span_match.hidden_state_from automaton pattern guards window slot first fuel = .ok (out, left)) :
    left.val ≤ fuel.val ∧
      (∀ state, out = some state → first.val ≤ state.val ∧ state.val < automaton.width.val ∧
        Supports automaton pattern guards window slot state ∧
        ∀ earlier : Usize, first.val ≤ earlier.val → earlier.val < state.val →
          ¬ Supports automaton pattern guards window slot earlier) := by
  let meaning (cursor : Usize × Usize) (answer : Option Usize × Usize) :=
    answer.2.val ≤ cursor.2.val ∧ ∀ state, answer.1 = some state →
      cursor.1.val ≤ state.val ∧ state.val < automaton.width.val ∧ Supports automaton pattern guards window slot state ∧
        ∀ earlier : Usize, cursor.1.val ≤ earlier.val → earlier.val < state.val →
          ¬ Supports automaton pattern guards window slot earlier
  unfold span_match.hidden_state_from span_match.hidden_state_from_loop at ran
  suffices checked : meaning (first, fuel) (out, left) from checked
  refine metered_loop (fuel := fun cursor => cursor.2.val) (valid := fun _ => True)
    (meaning := meaning) ?_ trivial ran
  rintro ⟨state, start⟩ _ event executed
  simp only [span_match.hidden_state_from_loop.body] at executed
  split at executed
  · rename_i within
    obtain ⟨⟨paid, balance⟩, charge, working⟩ := returnedBind executed
    have used := spend_exact charge
    cases paid with
    | false =>
      obtain rfl := (Result.ok_injective working).symm
      exact ⟨used.1, by simp⟩
    | true =>
      obtain ⟨⟨answer, rest⟩, checked, working⟩ := returnedBind working
      obtain ⟨remaining, supports, rejects⟩ := supports_hidden_state_checked checked
      have spent := remaining.trans_lt (used.2 rfl)
      cases answer with
      | none =>
        obtain rfl := (Result.ok_injective working).symm
        exact ⟨spent.le, by simp⟩
      | some bit =>
        cases bit with
        | false =>
          obtain ⟨next, incremented, done⟩ := returnedBind working
          obtain rfl := (Result.ok_injective done).symm
          have added := UScalar.add_equiv state 1#usize
          rw [incremented] at added
          have nextAt : next.val = state.val + 1 := added.2.1
          refine ⟨spent, trivial, fun answer later => ⟨later.1.trans spent.le, ?_⟩⟩
          intro found read
          obtain ⟨afterNext, inWidth, supported, least⟩ := later.2 found read
          change next.val ≤ found.val at afterNext
          have inRange : state.val ≤ found.val := by omega
          refine ⟨inRange, inWidth, supported, ?_⟩
          intro earlier fromStart before
          change state.val ≤ earlier.val at fromStart
          by_cases same : earlier = state
          · subst earlier
            exact rejects rfl
          · have different : earlier.val ≠ state.val := fun eq => same (UScalar.eq_of_val_eq eq)
            have fromNext : next.val ≤ earlier.val := by omega
            exact least earlier fromNext before
        | true =>
          obtain rfl := (Result.ok_injective working).symm
          refine ⟨spent.le, ?_⟩
          intro found read
          obtain rfl := Option.some.inj read
          exact ⟨le_rfl, within, supports rfl, fun earlier lower upper => (Nat.not_lt_of_ge lower upper).elim⟩
  · obtain rfl := (Result.ok_injective executed).symm
    exact ⟨le_rfl, by simp⟩

theorem hidden_state_checked {automaton : ground.Automaton} {pattern : PatternArena}
    {guards : Slice Usize} {window : source.Window} {slot fuel left : Usize} {out : Option Usize}
    (ran : span_match.hidden_state automaton pattern guards window slot fuel = .ok (out, left)) :
    left.val ≤ fuel.val ∧
      (∀ state, out = some state → Chosen automaton pattern guards window slot state) := by
  have checked := hidden_state_from_checked (first := 0#usize)
    (by simpa only [span_match.hidden_state] using ran)
  refine ⟨checked.1, fun found read => ?_⟩
  obtain ⟨_, inWidth, supported, least⟩ := checked.2 found read
  exact ⟨inWidth, supported, fun earlier => least earlier (Nat.zero_le _)⟩

end RwLogVerified.SpanGuardDomains
