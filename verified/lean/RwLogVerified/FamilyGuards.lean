import RwLogVerified.GroundAutomaton
import RwLogVerified.FamilyPorts
import RwlogRelational.Funs

/-! Guard decisions on canonical terms in the dynamic output arena. -/

namespace RwLogVerified.FamilyGuards

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_relational
open SourceCertificate (RawTerm TermAt TermRecord rawPattern returnedBind)

/-- The interning indexes return the actual handles of stored constructors. -/
structure Interned (terms : List TermRecord) (atoms : index.Radix)
    (applications : List (Option index.Radix)) : Prop where
  atom : ∀ {position : Nat} {symbolId : Usize}, terms[position]? = some (1#u8, symbolId, 0#usize) →
    ∃ id : Usize, atoms.get_value symbolId = .ok (some id) ∧ id.val = position
  application : ∀ {position : Nat} {left right : Usize}, terms[position]? = some (2#u8, left, right) →
    ∃ (branch : index.Radix) (id : Usize), applications[left.val]? = some (some branch) ∧
      branch.get_value right = .ok (some id) ∧ id.val = position

/-- Constructor interning makes handle inequality a valid test on ground terms. -/
theorem Interned.ground_injective {terms : List TermRecord} {atoms : index.Radix}
    {applications : List (Option index.Radix)} {spell : Nat → Sym}
    (interned : Interned terms atoms applications) (spelling : Function.Injective spell)
    {i j : Nat} {a b : GTerm}
    (first : SourceIndex.GroundAt terms spell i a) (second : SourceIndex.GroundAt terms spell j b)
    (equal : a = b) : i = j := by
  induction first generalizing j b with
  | sym read =>
    cases second with
    | sym other =>
      have code := UScalar.eq_of_val_eq (spelling (Term.sym.inj equal))
      cases code
      obtain ⟨id, found, position⟩ := interned.atom read
      obtain ⟨id', found', position'⟩ := interned.atom other
      have same := Option.some.inj (Result.ok_injective (found.symm.trans found'))
      exact position.symm.trans ((congrArg UScalar.val same).trans position')
    | app _ _ _ _ _ => cases equal
  | app read _ _ _ _ firstChild secondChild =>
    cases second with
    | sym _ => cases equal
    | app other _ _ left right =>
      obtain ⟨sameLeft, sameRight⟩ := Term.app.inj equal
      have leftID := UScalar.eq_of_val_eq (firstChild left sameLeft)
      have rightID := UScalar.eq_of_val_eq (secondChild right sameRight)
      cases leftID
      cases rightID
      obtain ⟨index, id, table, found, position⟩ := interned.application read
      obtain ⟨index', id', table', found', position'⟩ := interned.application other
      obtain rfl := Option.some.inj (Option.some.inj (table.symm.trans table'))
      have same := Option.some.inj (Result.ok_injective (found.symm.trans found'))
      exact position.symm.trans ((congrArg UScalar.val same).trans position')

/-- A stored state comes from the matching concrete automaton transition. -/
structure StateCacheAt (automaton : ground.Automaton) (terms : List TermRecord)
    (states : List (Option Usize)) : Prop where
  var : ∀ {position : Nat} {slot : Usize}, terms[position]? = some (0#u8, slot, 0#usize) →
    states[position]? = some none
  atom : ∀ {position : Nat} {symbolId state : Usize}, terms[position]? = some (1#u8, symbolId, 0#usize) →
    states[position]? = some (some state) → ground.atom_state automaton symbolId = .ok (some state)
  application : ∀ {position : Nat} {left right state : Usize}, terms[position]? = some (2#u8, left, right) →
    states[position]? = some (some state) → ∃ fn arg : Usize,
      states[left.val]? = some (some fn) ∧ states[right.val]? = some (some arg) ∧
      ground.application_state automaton fn arg = .ok (some state)

/-- A cached automaton state describes the instantiated term for every
valuation, including valuations of the other variables in a residual guard. -/
theorem StateCacheAt.sound {tape : source.SourceTape} {terms : Slice TermRecord}
    {states : List (Option Usize)} {automaton : ground.Automaton}
    {spell : Nat → Sym} {sorts : Sorts} {stateAt : Usize → GTerm → Prop}
    (cache : StateCacheAt automaton terms.val states)
    (model : GroundAutomaton.ModelAt tape automaton spell sorts stateAt)
    (spelled : ∀ (id : Usize) symbolId, tape.symbols.val[id.val]? = some symbolId → spell id.val = symbolId)
    {term state : Usize} {raw : RawTerm}
    (typed : TermAt tape.symbols terms term raw) (selected : states[term.val]? = some (some state))
    (valuation : Nat → GTerm) : stateAt state ((rawPattern raw).bind valuation) := by
  induction typed generalizing state with
  | var stored =>
    rw [cache.var stored] at selected
    cases selected
  | sym stored named =>
    have actual := model.atom (cache.atom stored selected)
    simpa only [rawPattern, Term.bind_sym, spelled _ _ named] using actual
  | app stored _ _ _ _ first second =>
    obtain ⟨fn, arg, fnAt, argAt, computed⟩ := cache.application stored selected
    exact model.apply (first fnAt) (second argAt) computed

private theorem same_argument {symbols : Slice String} {terms : Slice TermRecord} {left : Usize}
    {a b : RawTerm} (first : TermAt symbols terms left a) (second : TermAt symbols terms left b)
    (valuation : Nat → GTerm) : (rawPattern a).bind valuation = (rawPattern b).bind valuation :=
  congrArg (fun term => (rawPattern term).bind valuation) (DirectReference.source_unique first second)

private theorem different_ground_arguments {symbols : Slice String} {terms : Slice TermRecord}
    {atoms : index.Radix} {applications : List (Option index.Radix)} {flags : List Bool}
    {spell : Nat → Sym} (interned : Interned terms.val atoms applications)
    (shape : SourceIndex.GroundLayout terms.val flags symbols.val.length)
    (spelling : Function.Injective spell)
    (spelled : ∀ (id : Usize) symbolId, symbols.val[id.val]? = some symbolId → spell id.val = symbolId)
    {left right : Usize} {a b : RawTerm} (first : TermAt symbols terms left a)
    (second : TermAt symbols terms right b)
    (groundLeft : flags[left.val]? = some true) (groundRight : flags[right.val]? = some true)
    (different : left ≠ right) (valuation : Nat → GTerm) :
    (rawPattern a).bind valuation ≠ (rawPattern b).bind valuation := by
  obtain ⟨l, leftAt⟩ := (SourceIndex.ground_iff shape spell left.val).mp groundLeft
  obtain ⟨r, rightAt⟩ := (SourceIndex.ground_iff shape spell right.val).mp groundRight
  rw [GroundCertificate.ground_pattern spelled first leftAt valuation,
    GroundCertificate.ground_pattern spelled second rightAt valuation]
  exact fun equal => different (UScalar.eq_of_val_eq (interned.ground_injective spelling leftAt rightAt equal))

/-- The output's ground flags, constructor indexes, and cached state transitions. -/
structure OutputAt (tape : source.SourceTape) (automaton : ground.Automaton)
    (output : rwlog_family.Output index.Radix) : Prop where
  layout : SourceIndex.GroundLayout output.terms.deref.val output.ground.val tape.symbols.val.length
  interned : Interned output.terms.deref.val output.atoms output.applications.val
  cache : StateCacheAt automaton output.terms.deref.val output.states.val

private theorem vector_get {α : Type} {values : alloc.vec.Vec α} {position : Usize} {value : α}
    (stored : values.deref.val[position.val]? = some value) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values position = .ok value := by
  simp only [Runtime.Term.deref_list] at stored
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize,
    alloc.vec.Vec.getElem?_Nat_eq, stored]

private theorem vector_found {α : Type} {values : alloc.vec.Vec α} {position : Usize} {value : α}
    (read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) values position = .ok value) :
    values.val[position.val]? = some value := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq] at read
  cases found : values.val[position.val]? with
  | none => simp [found] at read
  | some actual => rw [found] at read; rw [Result.ok_injective read]

/-- Every decisive result of the actual output guard checker agrees with
the checked interpretation for every valuation of the output variables. -/
theorem decide_sound {tape : source.SourceTape} {admitted : gate.AdmittedSource} {spell : Nat → Sym}
    {S : Sorts} {stateAt : Usize → GTerm → Prop} {output : rwlog_family.Output index.Radix}
    (out : OutputAt tape admitted.automaton output)
    (model : GroundAutomaton.ModelAt tape admitted.automaton spell S stateAt)
    (spelling : Function.Injective spell)
    (spelled : ∀ (id : Usize) symbolId, tape.symbols.val[id.val]? = some symbolId → spell id.val = symbolId)
    (marked : ∀ code, admitted.protected.reference.input.disequality = some code →
      tape.symbols.val[code.val]? = some neSym)
    {guard : Usize} {raw : RawTerm} {answer : Bool}
    (typed : TermAt tape.symbols output.terms.deref guard raw)
    (ran : rwlog_family.Output.decide FamilyPorts.radix FamilyPorts.sorts output admitted guard =
      .ok (some answer)) :
    ∀ valuation : Nat → GTerm, answer = true ↔ (rawPattern raw).bind valuation ∈ S.interp := by
  intro valuation
  unfold rwlog_family.Output.decide at ran
  cases typed with
  | var stored | sym stored _ =>
    simp only [vector_get stored, bind_ok] at ran
    change (ok none : Result (Option Bool)) = .ok (some answer) at ran
    cases Result.ok_injective ran
  | @app guard head arg rawHead rawArg guardRead _ _ headAt argAt =>
    simp only [vector_get guardRead, bind_ok] at ran
    change Aeneas.Std.bind
      (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) output.terms head) _ =
      .ok (some answer) at ran
    cases headAt with
    | var read =>
      simp only [vector_get read, bind_ok] at ran
      change (ok none : Result (Option Bool)) = .ok (some answer) at ran
      cases Result.ok_injective ran
    | @sym head symbolId label read named =>
      simp only [vector_get read, bind_ok] at ran
      change Aeneas.Std.bind
        (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) output.states arg) _ =
        .ok (some answer) at ran
      obtain ⟨state, stateRead, rest⟩ := returnedBind ran
      cases state with
      | none => simp at rest
      | some state =>
        obtain ⟨column, columnAt, reported⟩ := returnedBind rest
        change ground.sort_column admitted.automaton symbolId = .ok column at columnAt
        have interpreted := model.column named columnAt
        have evaluated := out.cache.sound model spelled argAt (vector_found stateRead) valuation
        change answer = true ↔ S.Mem label ((rawPattern rawArg).bind valuation)
        cases column with
        | none =>
          obtain rfl := (Option.some.inj (Result.ok_injective reported)).symm
          simp [interpreted]
        | some column =>
          exact interpreted evaluated reported
    | @app head op left rawOp rawLeft headRead _ _ opAt leftAt =>
      simp only [vector_get headRead, bind_ok] at ran
      change Aeneas.Std.bind
        (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) output.terms op) _ =
        .ok (some answer) at ran
      cases opAt with
      | var read | app read _ _ _ _ =>
        simp only [vector_get read, bind_ok] at ran
        change (ok none : Result (Option Bool)) = .ok (some answer) at ran
        cases Result.ok_injective ran
      | @sym op symbolId label read named =>
        simp only [vector_get read, bind_ok] at ran
        change Aeneas.Std.bind (FamilyPorts.sorts.disequality admitted) _ = .ok (some answer) at ran
        obtain ⟨marker, markerRead, result⟩ := returnedBind ran
        cases marker with
        | none => simp at result
        | some code =>
          by_cases sameCode : code = symbolId
          · subst code
            simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at result
            have retained : admitted.protected.reference.input.disequality = some symbolId :=
              Result.ok_injective markerRead
            have eqLabel := Option.some.inj (named.symm.trans (marked symbolId retained))
            subst label
            change answer = true ↔ neSym = neSym ∧
              (rawPattern rawLeft).bind valuation ≠ (rawPattern rawArg).bind valuation
            simp only [eq_self, true_and]
            by_cases same : left = arg
            · simp only [same, ite_true] at result
              obtain rfl := (Option.some.inj (Result.ok_injective result)).symm
              rw [same_argument (same ▸ leftAt) argAt valuation]
              simp
            · simp only [same, ite_false] at result
              obtain ⟨flag, leftFlag, next⟩ := returnedBind result
              cases flag with
              | false => simp at next
              | true =>
                obtain ⟨flag, rightFlag, decided⟩ := returnedBind next
                cases flag with
                | false => simp at decided
                | true =>
                  obtain rfl := (Option.some.inj (Result.ok_injective decided)).symm
                  have unequal := different_ground_arguments out.interned out.layout spelling spelled
                    leftAt argAt (vector_found leftFlag) (vector_found rightFlag) same valuation
                  simp [unequal]
          · simp [sameCode] at result

end RwLogVerified.FamilyGuards
