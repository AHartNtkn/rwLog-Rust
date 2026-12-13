import RwLogVerified.GroundCertificate
import RwLogVerified.GroundIndex
import RwLogVerified.GroundMember
import RwLogVerified.Gate
import RwLogVerified.SortCertificate.SortWellFormedNative
import RwLogVerified.DirectReference.ReadHeap

/-! Relate cached states of the checked source DAG to the verified sort automaton. -/
namespace RwLogVerified.GroundAutomaton

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open RwLog.Optimized.TreeAutomata (Automaton)
open Runtime.Sorts
open SourceCertificate (RawTerm TermAt rawPattern returnedBind)
open TableScan (read_vec read_slice row_read)

structure ModelAt (tape : source.SourceTape) (automaton : ground.Automaton)
    (spell : Nat → Sym) (S : Sorts) (stateAt : Usize → GTerm → Prop) : Prop where
  source : ∀ {term raw state}, TermAt tape.symbols tape.terms term raw →
    ground.source_state automaton term = .ok (some state) →
    ∀ σ : Nat → GTerm, stateAt state ((rawPattern raw).bind σ)
  source_ground : ∀ {term value state}, SourceIndex.GroundAt tape.terms.val spell term.val value →
    ground.source_state automaton term = .ok (some state) → stateAt state value
  atom : ∀ {code state}, ground.atom_state automaton code = .ok (some state) →
    stateAt state (.sym (spell code.val))
  apply : ∀ {left right out a b}, stateAt left a → stateAt right b →
    ground.application_state automaton left right = .ok (some out) →
    stateAt out (.app a b)
  known_symbol : ∀ {code}, ground.knows_symbol automaton code = .ok true →
    ∃ label, tape.symbols.val[code.val]? = some label
  column : ∀ {sortId label selected}, tape.symbols.val[sortId.val]? = some label →
    ground.sort_column automaton sortId = .ok selected →
    match selected with
    | none => ∀ value, ¬ S.Mem label value
    | some column => ∀ {state value answer}, stateAt state value →
        ground.column_member automaton column state = .ok (some answer) →
        (answer = true ↔ S.Mem label value)
  column_total : ∀ {sortId label column}, tape.symbols.val[sortId.val]? = some label →
    ground.sort_column automaton sortId = .ok (some column) → ∀ value,
      ∃ state answer, stateAt state value ∧ ground.column_member automaton column state = .ok (some answer)
  total : ∀ {code column}, ground.sort_column automaton code = .ok (some column) →
    ∀ term, ∃ state, state.val < automaton.width.val ∧ stateAt state term
  singleton : ∀ {state left right}, ground.singleton_state automaton state = .ok true →
    stateAt state left → stateAt state right → left = right
  inhabited : ∀ {state : Usize}, state.val < automaton.width.val → ∃ value, stateAt state value
  functional : ∀ {a b value}, stateAt a value → stateAt b value → a = b

def AutomatonAt (tape : source.SourceTape) (automaton : ground.Automaton)
    (spell : Nat → Sym) (S : Sorts) : Prop :=
  ∃ stateAt, ModelAt tape automaton spell S stateAt

theorem ModelAt.sort_reduction {tape scope spell key S stateAt}
    (model : ModelAt tape scope.automaton spell S stateAt)
    (known : GroundCertificate.ScopeAt tape scope spell key S) :
    TableScan.SortReductionAt scope spell S.interp := by
  refine ⟨stateAt, ⟨model.total, model.atom, model.apply, ?_, model.singleton⟩⟩
  intro code column state term recognized selected actual absent
  obtain ⟨label, named⟩ := model.known_symbol recognized
  rw [known.spells code label named, Sorts.sort_mem_interp]
  exact fun held => Bool.false_ne_true ((model.column named selected actual absent).mpr held)

theorem ModelAt.member {tape : source.SourceTape} {automaton : ground.Automaton}
    {spell : Nat → Sym} {S : Sorts} {stateAt : Usize → GTerm → Prop}
    (model : ModelAt tape automaton spell S stateAt)
    {sortId argument : Usize} {label : Sym} {raw : RawTerm} {answer : Bool}
    (named : tape.symbols.val[sortId.val]? = some label)
    (typed : TermAt tape.symbols tape.terms argument raw)
    (ran : ground.member automaton sortId argument = .ok (some answer)) (σ : Nat → GTerm) :
    answer = true ↔ S.Mem label ((rawPattern raw).bind σ) := by
  unfold ground.member at ran
  obtain ⟨selected, selectedAt, rest⟩ := returnedBind ran
  have member := model.column named selectedAt
  cases selected with
  | none =>
    obtain rfl := (Option.some.inj (Result.ok_injective rest)).symm
    simp [member]
  | some index =>
    obtain ⟨cached, cachedAt, checked⟩ := returnedBind rest
    cases cached with
    | none => simp at checked
    | some state => exact member (model.source typed cachedAt σ) checked

private theorem application_read {automaton : ground.Automaton} {left right out : Usize}
    (ran : ground.application_state automaton left right = .ok (some out)) :
    automaton.applications.val[left.val * automaton.width.val + right.val]? = some out := by
  simp only [ground.application_state, bind_ok, lift, read_vec] at ran
  cases rowAt : Usize.checked_mul left automaton.width with
  | none => simp [rowAt] at ran
  | some row =>
    cases positionAt : Usize.checked_add row right with
    | none => simp [rowAt, positionAt] at ran
    | some position =>
      have product := Usize.checked_mul_bv_spec left automaton.width
      have sum := Usize.checked_add_bv_spec row right
      rw [rowAt] at product
      rw [positionAt] at sum
      have read : automaton.applications.val[position.val]? = some out := by
        cases entry : automaton.applications.val[position.val]? <;>
          simp [rowAt, positionAt, entry] at ran ⊢
        exact ran
      simpa only [sum.2.1, product.2.1] using read

private def CacheAt (tape : source.SourceTape) {n : Nat} (machine : Automaton (Fin n))
    (states : List (Option Usize)) : Prop :=
  ∀ {position state term}, states[position.val]? = some (some state) →
    TermAt tape.symbols tape.terms position term →
      ∃ value : GTerm, (∀ σ : Nat → GTerm, (rawPattern term).bind σ = value) ∧
        state.val = (machine.run value).val

private theorem state_form (automaton : ground.Automaton) (states : Slice (Option Usize))
    (tag : U8) (first second : Usize) :
    ground.term_state automaton states (tag, first, second) =
      (match tag with
      | 1#uscalar =>
        match second.val with
        | 0 => match automaton.atoms.val[first.val]? with
          | none => ok none
          | some _ => ok automaton.atoms.val[first.val]?
        | _ => ok none
      | 2#uscalar =>
        match states.val[first.val]? with
        | none => ok none
        | some left => match left with
          | none => ok none
          | some leftState => match states.val[second.val]? with
            | none => ok none
            | some right => match right with
              | none => ok none
              | some rightState => do
                let row ← lift (leftState.checked_mul automaton.width)
                match row with
                | none => ok none
                | some row =>
                  let index ← lift (row.checked_add rightState)
                  match index with
                  | none => ok none
                  | some index => match automaton.applications.val[index.val]? with
                    | none => ok none
                    | some _ => ok automaton.applications.val[index.val]?
      | _ => ok none) := by
  simp only [ground.term_state, ground.atom_state, ground.application_state, read_slice,
    bind_ok, Runtime.Term.deref_list]
  rfl

private theorem state_on_application {automaton : ground.Automaton}
    {states : Slice (Option Usize)} {lhs rhs actual : Usize}
    (ran : ground.term_state automaton states (2#u8, lhs, rhs) = .ok (some actual)) :
    ∃ left right, states.val[lhs.val]? = some (some left) ∧
      states.val[rhs.val]? = some (some right) ∧
      automaton.applications.val[left.val * automaton.width.val + right.val]? = some actual := by
  rw [state_form] at ran
  split at ran
  · rename_i impossible
    exact ((by decide : (2#u8 : U8) ≠ 1#u8) impossible).elim
  · cases leftAt : states.val[lhs.val]? with
    | none => simp [leftAt] at ran
    | some left =>
      cases left with
      | none => simp [leftAt] at ran
      | some a =>
        cases rightAt : states.val[rhs.val]? with
        | none => simp [leftAt, rightAt] at ran
        | some right =>
          cases right with
          | none => simp [leftAt, rightAt] at ran
          | some b =>
            cases rowAt : Usize.checked_mul a automaton.width with
            | none => simp [leftAt, rightAt, rowAt, lift] at ran
            | some row =>
              cases positionAt : Usize.checked_add row b with
              | none => simp [leftAt, rightAt, rowAt, positionAt, lift] at ran
              | some position =>
                have product := Usize.checked_mul_bv_spec a automaton.width
                have sum := Usize.checked_add_bv_spec row b
                rw [rowAt] at product
                rw [positionAt] at sum
                have read : automaton.applications.val[position.val]? = some actual := by
                  cases amount : automaton.applications.val[position.val]? <;>
                    simp [leftAt, rightAt, rowAt, positionAt, lift, amount] at ran ⊢
                  exact ran
                exact ⟨a, b, rfl, rfl, by simpa only [sum.2.1, product.2.1] using read⟩
  · simp at ran

private def AtomStates (tape : source.SourceTape) {n : Nat} (machine : Automaton (Fin n))
    (atoms : List Usize) : Prop :=
  ∀ {symbol : Usize} {label state}, tape.symbols.val[symbol.val]? = some label →
    atoms[symbol.val]? = some state → state.val = (machine.symbol label).val

private theorem raw_term_of_ground {tape : source.SourceTape} {spell : Nat → Sym}
    {flags : List Bool} {id : Usize} {value : GTerm}
    (layout : SourceIndex.GroundLayout tape.terms.val flags tape.symbols.val.length)
    (grounded : SourceIndex.GroundAt tape.terms.val spell id.val value) :
    ∃ raw, TermAt tape.symbols tape.terms id raw := by
  generalize width : id.val = position at grounded
  induction grounded generalizing id with
  | sym read =>
    cases layout.records _ _ read with
    | sym _ inside _ =>
      exact ⟨_, .sym (width.symm ▸ read) (List.getElem?_eq_getElem inside)⟩
  | app read beforeLeft beforeRight lhs rhs left right =>
    obtain ⟨l, typedLeft⟩ := left rfl
    obtain ⟨r, typedRight⟩ := right rfl
    exact ⟨.App l r, .app (width.symm ▸ read) (by scalar_tac)
      (by scalar_tac) typedLeft typedRight⟩

private theorem cache_entry {tape : source.SourceTape} {automaton : ground.Automaton}
    {nm : Option Nat → Sym} {machine : TreeAutomataNative.Machine}
    {valid : TreeAutomataNative.Valid machine} {states : Slice (Option Usize)}
    (atoms : AtomStates tape (TreeAutomataNative.model nm machine valid) automaton.atoms.val)
    (applications : automaton.applications.val = machine.application.val)
    (width : automaton.width.val = machine.accepting.val.length)
    (cached : CacheAt tape (TreeAutomataNative.model nm machine valid) states.val)
    {position state : Usize} {raw : RawTerm} {record : SourceCertificate.TermRecord}
    (typed : TermAt tape.symbols tape.terms position raw)
    (stored : tape.terms.val[position.val]? = some record)
    (ran : ground.term_state automaton states record = .ok (some state)) :
    ∃ value : GTerm, (∀ σ : Nat → GTerm, (rawPattern raw).bind σ = value) ∧
      state.val = ((TreeAutomataNative.model nm machine valid).run value).val := by
  cases typed with
  | var same =>
    obtain rfl := Option.some.inj (stored.symm.trans same)
    rw [state_form] at ran
    split at ran
    · rename_i impossible
      exact ((by decide : (0#u8 : U8) ≠ 1#u8) impossible).elim
    · rename_i impossible
      exact ((by decide : (0#u8 : U8) ≠ 2#u8) impossible).elim
    · simp at ran
  | @sym atId code spelling same spelled =>
    obtain rfl := Option.some.inj (stored.symm.trans same)
    have read : automaton.atoms.val[code.val]? = some state := by
      rw [state_form] at ran
      split at ran
      · cases atom : automaton.atoms.val[code.val]? <;> simp_all
      · rename_i impossible
        exact ((by decide : (1#u8 : U8) ≠ 2#u8) impossible).elim
      · simp at ran
    exact ⟨.sym _, fun _ => rfl, atoms spelled read⟩
  | app same _ _ lhs rhs =>
    obtain rfl := Option.some.inj (stored.symm.trans same)
    obtain ⟨left, right, atLeft, atRight, atResult⟩ := state_on_application ran
    obtain ⟨l, lValue, leftAt⟩ := cached atLeft lhs
    obtain ⟨r, rValue, rightAt⟩ := cached atRight rhs
    let model := TreeAutomataNative.model nm machine valid
    change left.val = (model.run l).val at leftAt
    change right.val = (model.run r).val at rightAt
    rw [applications, width, leftAt, rightAt] at atResult
    have inside := TreeAutomataNative.application_index_lt machine valid (model.run l) (model.run r)
    rw [List.getElem?_eq_getElem inside] at atResult
    refine ⟨.app l r, fun σ => ?_, ?_⟩
    · simp [rawPattern, lValue, rValue]
    · exact congrArg UScalar.val (Option.some.inj atResult).symm

private theorem cached_states_loop {tape : source.SourceTape} {automaton : ground.Automaton}
    {nm : Option Nat → Sym} {machine : TreeAutomataNative.Machine}
    {valid : TreeAutomataNative.Valid machine}
    (atoms : AtomStates tape (TreeAutomataNative.model nm machine valid) automaton.atoms.val)
    (applications : automaton.applications.val = machine.application.val)
    (width : automaton.width.val = machine.accepting.val.length)
    {known result : alloc.vec.Vec (Option Usize)} {cursor : Usize}
    (aligned : known.val.length = cursor.val)
    (cached : CacheAt tape (TreeAutomataNative.model nm machine valid) known.val)
    (ran : ground.source_states_loop tape.terms automaton known cursor = .ok result) :
    CacheAt tape (TreeAutomataNative.model nm machine valid) result.val := by
  generalize rank : tape.terms.val.length - cursor.val = remaining
  induction remaining using Nat.strong_induction_on generalizing known cursor with
  | h remaining ih =>
    unfold ground.source_states_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, ranTick, tail⟩ := returnedBind ran
    change ground.source_states_loop.body tape.terms automaton known cursor = .ok tick at ranTick
    unfold ground.source_states_loop.body at ranTick
    dsimp only at ranTick
    split at ranTick
    · rename_i inRange
      obtain ⟨record, visited, work⟩ := returnedBind ranTick
      obtain ⟨state, evaluated, written⟩ := returnedBind work
      obtain ⟨extended, pushed, moving⟩ := returnedBind written
      obtain ⟨next, moved, continued⟩ := returnedBind moving
      obtain rfl := (Result.ok_injective continued).symm
      have inside : cursor.val < tape.terms.val.length := by scalar_tac
      have append := DirectReference.vec_push_result pushed
      have stepAt := UScalar.add_equiv cursor 1#usize
      rw [moved] at stepAt
      have shifted : next.val = cursor.val + 1 := stepAt.2.1
      have nextAligned : extended.val.length = next.val := by rw [append]; simp [aligned, shifted]
      have nextCache : CacheAt tape (TreeAutomataNative.model nm machine valid) extended.val := by
        intro position observed raw recorded typed
        rw [append] at recorded
        by_cases old : position.val < known.val.length
        · rw [List.getElem?_append_left old] at recorded
          exact cached recorded typed
        · have bound := (List.getElem?_eq_some_iff.mp recorded).choose
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at bound
          have positionAt : position = cursor := UScalar.eq_of_val_eq (by omega)
          subst position
          rw [List.getElem?_append_right (by omega)] at recorded
          have fresh : state = some observed := by
            have zero : cursor.val - known.val.length = 0 := by omega
            simpa only [zero, List.getElem?_cons_zero, Option.some.injEq] using recorded
          rw [fresh] at evaluated
          refine cache_entry atoms applications width ?_ typed (row_read visited) evaluated
          intro p s t knownAt sourceAt
          exact cached (by simpa only [Runtime.Term.deref_list] using knownAt) sourceAt
      intro p s t knownAt sourceAt
      exact ih (tape.terms.val.length - next.val) (by omega) nextAligned nextCache tail rfl knownAt sourceAt
    · obtain rfl := (Result.ok_injective ranTick).symm
      obtain rfl := (Result.ok_injective tail).symm
      exact cached

private theorem cached_states {tape : source.SourceTape} {automaton : ground.Automaton}
    {nm : Option Nat → Sym} {machine : TreeAutomataNative.Machine}
    {valid : TreeAutomataNative.Valid machine} {result : alloc.vec.Vec (Option Usize)}
    (atoms : AtomStates tape (TreeAutomataNative.model nm machine valid) automaton.atoms.val)
    (applications : automaton.applications.val = machine.application.val)
    (width : automaton.width.val = machine.accepting.val.length)
    (ran : ground.source_states tape.terms automaton = .ok result) :
    CacheAt tape (TreeAutomataNative.model nm machine valid) result.val :=
  cached_states_loop atoms applications width rfl (by intro _ _ _ impossible; simp at impossible) ran

private def singletonWitness (row : rwlog_sorts.tree_cardinality.StateWitness) : Bool :=
  match row.grade with
  | .One => true
  | _ => false

private theorem singleton_states_loop {witnesses : Slice rwlog_sorts.tree_cardinality.StateWitness}
    {flags result : alloc.vec.Vec Bool} {cursor : Usize}
    (aligned : flags.val = (witnesses.val.take cursor.val).map singletonWitness)
    (bounded : cursor.val ≤ witnesses.val.length)
    (ran : ground.singleton_states_loop witnesses flags cursor = .ok result) :
    result.val = witnesses.val.map singletonWitness := by
  generalize rank : witnesses.val.length - cursor.val = remaining
  induction remaining using Nat.strong_induction_on generalizing flags cursor with
  | h remaining ih =>
    unfold ground.singleton_states_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨tick, ranTick, tail⟩ := returnedBind ran
    change ground.singleton_states_loop.body witnesses flags cursor = .ok tick at ranTick
    unfold ground.singleton_states_loop.body at ranTick
    dsimp only at ranTick
    split at ranTick
    · rename_i inRange
      obtain ⟨row, visited, grading⟩ := returnedBind ranTick
      have inside : cursor.val < witnesses.val.length := by scalar_tac
      have proceed (step :
          (do
            let extended ← alloc.vec.Vec.push flags (singletonWitness row)
            let next : Usize ← cursor + 1#usize
            ok (cont (extended, next))) = .ok tick) :
          result.val = witnesses.val.map singletonWitness := by
        obtain ⟨extended, pushed, moving⟩ := returnedBind step
        obtain ⟨next, moved, continued⟩ := returnedBind moving
        obtain rfl := (Result.ok_injective continued).symm
        have stepAt := UScalar.add_equiv cursor 1#usize
        rw [moved] at stepAt
        have shifted : next.val = cursor.val + 1 := stepAt.2.1
        have rowAt := row_read visited
        rw [List.getElem?_eq_getElem inside] at rowAt
        have nextPrefix : extended.val = (witnesses.val.take next.val).map singletonWitness := by
          rw [DirectReference.vec_push_result pushed, aligned, shifted,
            List.take_succ_eq_append_getElem inside, List.map_append, List.map_singleton,
            Option.some.inj rowAt]
        exact ih (witnesses.val.length - next.val) (by omega) nextPrefix (by omega) tail rfl
      apply proceed
      cases grade : row.grade <;> simpa only [singletonWitness, grade, bind_tc_eq] using grading
    · rename_i atEnd
      obtain rfl := (Result.ok_injective ranTick).symm
      obtain rfl := (Result.ok_injective tail).symm
      have finished : cursor.val = witnesses.val.length := by scalar_tac
      simpa [finished] using aligned

private theorem singleton_states_exact {witnesses : Slice rwlog_sorts.tree_cardinality.StateWitness}
    {flags : alloc.vec.Vec Bool} (ran : ground.singleton_states witnesses = .ok flags) :
    flags.val = witnesses.val.map singletonWitness :=
  singleton_states_loop rfl (Nat.zero_le _) ran

private theorem singleton_state_read {automaton : ground.Automaton} {state : Usize}
    (ran : ground.singleton_state automaton state = .ok true) :
    automaton.singletons.val[state.val]? = some true := by
  simp only [ground.singleton_state, read_vec, bind_ok] at ran
  cases stored : automaton.singletons.val[state.val]? with
  | none => simp [stored] at ran
  | some bit => cases bit <;> simp_all

private theorem same_singleton_fiber {nm : Option Nat → Sym} {machine : TreeAutomataNative.Machine}
    {valid : TreeAutomataNative.Valid machine} {rows : List rwlog_sorts.tree_cardinality.StateWitness}
    {state : Usize} {left right : GTerm} (grades : TreeCardinalityNative.GradesAt nm machine valid rows)
    (single : TreeCardinalityNative.gradeAt rows state.val = .One)
    (leftAt : state.val = ((TreeAutomataNative.model nm machine valid).run left).val)
    (rightAt : state.val = ((TreeAutomataNative.model nm machine valid).run right).val) : left = right := by
  let model := TreeAutomataNative.model nm machine valid
  have grade : TreeCardinalityNative.stateGrades machine rows (model.run left) = .one := by
    unfold TreeCardinalityNative.stateGrades
    rw [← leftAt, single]
    rfl
  have certified := grades.2 (model.run left)
  rw [grade] at certified
  obtain ⟨term, unique⟩ := certified
  let fiber := RwLog.Optimized.TreeAutomata.CardinalityCertificate.fiber model (model.run left)
  have leftMember : left ∈ fiber := rfl
  have rightMember : right ∈ fiber := Fin.ext (rightAt.symm.trans leftAt)
  change fiber = {term} at unique
  rw [unique] at leftMember rightMember
  exact (Set.mem_singleton_iff.mp leftMember).trans (Set.mem_singleton_iff.mp rightMember).symm

theorem empty_model {input : machine.Input} {tape : source.SourceTape}
    {automaton : ground.Automaton} {spell : Nat → Sym} {S : Sorts}
    (empty : ground.empty input = .ok automaton) (declared : S = []) :
    AutomatonAt tape automaton spell S := by
  unfold ground.empty at empty
  obtain ⟨_, _, returned⟩ := returnedBind empty
  obtain rfl := (Result.ok_injective returned).symm
  refine ⟨fun _ _ => False, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro term raw state typed ran
    simp [ground.source_state, read_vec, alloc.vec.Vec.new] at ran
  · intro term value state typed ran
    simp [ground.source_state, read_vec, alloc.vec.Vec.new] at ran
  · intro code state ran
    simp [ground.atom_state, read_vec, alloc.vec.Vec.new] at ran
  · intro _ _ _ _ _ impossible _
    exact impossible.elim
  · intro id ran
    simp [ground.knows_symbol, alloc.vec.Vec.new] at ran
  · intro sortId label selected spelled ran
    have noneAt : selected = none := by
      simpa [ground.sort_column, read_vec, alloc.vec.Vec.new] using ran.symm
    subst selected
    intro value h
    cases h <;> simp_all
  · intro sortId label column spelled ran
    simp [ground.sort_column, read_vec, alloc.vec.Vec.new] at ran
  · intro code column ran
    simp [ground.sort_column, read_vec, alloc.vec.Vec.new] at ran
  · intro state left right _ impossible _
    exact impossible.elim
  · intro state inside
    exact (Nat.not_lt_zero state.val inside).elim
  · intro a b value impossible _
    exact impossible.elim

theorem prepared_model {input : machine.Input} {tape : source.SourceTape}
    {declarations : Slice GroundIndex.RawDeclaration} {count : Usize}
    {owned : rwlog_sorts.sort_wellformed.OwnedCertificate} {automaton : ground.Automaton}
    {nm : Option Nat → Sym} {encoded : Slice rwlog_sorts.sort_decision.Declaration} {S : Sorts}
    {accepting : Slice Bool} {certificate : rwlog_sorts.sort_wellformed.Certificate}
    {limits : rwlog_sorts.sort_wellformed.Limits} {spell : Nat → Sym} {flags : List Bool}
    (injective : Function.Injective nm)
    (names : ∀ i label, tape.symbols.val[i]? = some label → nm (some i) = label)
    (spelled : ∀ (code : Usize) label, tape.symbols.val[code.val]? = some label → spell code.val = label)
    (layout : SourceIndex.GroundLayout tape.terms.val flags tape.symbols.val.length)
    (bounded : count.val = tape.symbols.val.length)
    (terms : input.terms.deref = tape.terms)
    (sorts : SortDecision.SortsAt nm encoded S)
    (declarationNames : encoded.val.map (fun row => row.name.val) =
      declarations.val.map (fun row => row.1.val))
    (witness : owned.view accepting = .ok certificate)
    (accepted : SortWellFormedNative.CertificateAt nm encoded certificate limits)
    (inhabited : SortWellFormedNative.InhabitedRows certificate.cardinalities.val)
    (prepared : ground.prepare input declarations count owned = .ok automaton) :
    AutomatonAt tape automaton spell S := by
  obtain ⟨largest, checked, grades⟩ := accepted
  obtain ⟨symbolsAt, defaultAt, appsAt, _, shapesAt, columnsAt, _, cardinalitiesAt, _⟩ :=
    Gate.owned_view_tables witness
  unfold ground.prepare at prepared
  obtain ⟨atoms, atomRun, named⟩ := returnedBind prepared
  obtain ⟨nameIndex, indexRun, collected⟩ := returnedBind named
  obtain ⟨members, memberRun, single⟩ := returnedBind collected
  obtain ⟨singletons, singletonRun, walked⟩ := returnedBind single
  obtain ⟨states, stateRun, cached⟩ := returnedBind walked
  obtain ⟨_, _, returned⟩ := returnedBind cached
  obtain rfl := (Result.ok_injective returned).symm
  let machine := SortMutualAutomata.TableOf certificate.states
  have distinct : (owned.symbols.val.map (·.symbol)).Nodup := by
    simpa only [machine, SortMutualAutomata.TableOf, symbolsAt, Runtime.Term.deref_list]
      using checked.valid.symbols.distinct
  have rootStates : AtomStates tape (TreeAutomataNative.model nm machine checked.valid) atoms.val := by
    intro symbol spelling state stored found
    have inside := (List.getElem?_eq_some_iff.mp stored).choose
    have distinctSlice : (owned.symbols.deref.val.map (·.symbol)).Nodup := by
      simpa only [Runtime.Term.deref_list] using distinct
    have exactAtom := (GroundIndex.atom_index_exact distinctSlice atomRun).2 symbol.val (by omega)
    obtain rfl := Option.some.inj (found.symm.trans exactAtom)
    rw [← names _ _ stored, ← TreeAutomataNative.symbol_value_model injective machine checked.valid]
    simp [GroundIndex.atomAt, machine, SortMutualAutomata.TableOf, symbolsAt, defaultAt,
      Runtime.Term.deref_list]
  have applications : owned.applications.val = machine.application.val := by
    simp [machine, SortMutualAutomata.TableOf, appsAt, Runtime.Term.deref_list]
  have width : owned.shapes.len.val = machine.accepting.val.length := by
    simpa [machine, SortMutualAutomata.TableOf, shapesAt, Runtime.Term.deref_list] using checked.width
  rw [terms] at stateRun
  have cache : CacheAt tape (TreeAutomataNative.model nm machine checked.valid) states.val := by
    intro p s t knownAt sourceAt
    exact cached_states rootStates applications width stateRun knownAt sourceAt
  let model := TreeAutomataNative.model nm machine checked.valid
  refine ⟨fun state term => state.val = (model.run term).val, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro term raw state typed ran σ
    have read := GroundMember.source_state_at ran
    obtain ⟨value, meaning, evaluated⟩ := cache read typed
    rw [meaning σ]
    exact evaluated
  · intro term value state typed ran
    obtain ⟨raw, valid⟩ := raw_term_of_ground layout typed
    obtain ⟨cachedValue, meaning, evaluated⟩ := cache (GroundMember.source_state_at ran) valid
    let σ : Nat → GTerm := fun _ => value
    have same := GroundCertificate.ground_pattern spelled valid typed σ
    rw [meaning σ] at same
    rw [← same]
    exact evaluated
  · intro code state ran
    simp only [ground.atom_state, read_vec, bind_ok] at ran
    have read : atoms.val[code.val]? = some state := by
      cases atCode : atoms.val[code.val]? <;> simp_all
    have length := (GroundIndex.atom_index_exact
      (by simpa only [Runtime.Term.deref_list] using distinct) atomRun).1
    have inTape : code.val < tape.symbols.val.length := by
      rw [← bounded, ← length]
      exact (List.getElem?_eq_some_iff.mp read).choose
    have found := List.getElem?_eq_getElem inTape
    rw [spelled code _ found]
    exact rootStates found read
  · intro left right out a b leftAt rightAt ran
    have read := application_read ran
    change owned.applications.val[left.val * owned.shapes.len.val + right.val]? = some out at read
    rw [applications, width, leftAt, rightAt] at read
    have inside := TreeAutomataNative.application_index_lt machine checked.valid (model.run a) (model.run b)
    rw [List.getElem?_eq_getElem inside] at read
    exact congrArg UScalar.val (Option.some.inj read).symm
  · intro id ran
    have width := (GroundIndex.declaration_index_exact indexRun).1
    have inside : id.val < tape.symbols.val.length := by
      simp only [ground.knows_symbol] at ran
      have index := of_decide_eq_true (Result.ok_injective ran)
      change id.val < nameIndex.len.val at index
      rwa [← bounded, ← width]
    exact ⟨_, List.getElem?_eq_getElem inside⟩
  · intro sortId label selected found ran
    have indexAt := (GroundIndex.declaration_index_exact indexRun).2 sortId.val
      (by rw [bounded]; exact (List.getElem?_eq_some_iff.mp found).choose)
    have membersAt : members.val = certificate.states.columns.val.map (·.member) := by
      rw [GroundIndex.member_columns_exact memberRun, columnsAt, Runtime.Term.deref_list]
    have decided := GroundMember.sort_column_exact sorts injective declarationNames indexAt
      (names _ _ found) ran
    cases selected with
    | none => exact decided
    | some column =>
      obtain ⟨code, _, _, first, labelAt⟩ := decided
      intro state value answer stateAt checkedMember
      exact GroundMember.column_member_exact checked sorts injective membersAt first labelAt stateAt checkedMember
  · intro sortId label column found ran value
    have indexAt := (GroundIndex.declaration_index_exact indexRun).2 sortId.val
      (by rw [bounded]; exact (List.getElem?_eq_some_iff.mp found).choose)
    obtain ⟨_, _, columnIn, _, _⟩ := GroundMember.sort_column_exact sorts injective declarationNames indexAt
      (names _ _ found) ran
    obtain ⟨row, auxiliary, rowAt, _, rowChecked⟩ := checked.columns column.val columnIn columnIn
    have membersAt : members.val = certificate.states.columns.val.map (·.member) := by
      rw [GroundIndex.member_columns_exact memberRun, columnsAt, Runtime.Term.deref_list]
    have stored : members.val[column.val]? = some row.member := by
      rw [membersAt, List.getElem?_map, rowAt, Option.map_some]
    have stateBound : (model.run value).val < owned.shapes.len.val := width.symm ▸ (model.run value).isLt
    let state := Usize.ofNatCore (model.run value).val (stateBound.trans owned.shapes.len.hmax)
    have inside : state.val < row.member.val.length := by
      rw [rowChecked.members, checked.width]
      exact (model.run value).isLt
    refine ⟨state, row.member.val[state.val], rfl, ?_⟩
    simp only [ground.column_member, read_vec, bind_ok, stored, List.getElem?_eq_getElem inside]
  · intro code column selected term
    have inside : (model.run term).val < owned.shapes.len.val := width.symm ▸ (model.run term).isLt
    let state := Usize.ofNatCore (model.run term).val (inside.trans owned.shapes.len.hmax)
    exact ⟨state, inside, rfl⟩
  · intro state left right ran leftAt rightAt
    have bitAt := singleton_state_read ran
    change singletons.val[state.val]? = some true at bitAt
    rw [singleton_states_exact singletonRun, List.getElem?_map] at bitAt
    cases found : owned.witnesses.deref.val[state.val]? with
    | none => simp [found] at bitAt
    | some row =>
      have one : row.grade = .One := by
        cases grade : row.grade <;> simp_all [singletonWitness]
      have nativeGrade : TreeCardinalityNative.gradeAt certificate.cardinalities.val state.val = .One := by
        rw [cardinalitiesAt]
        simp [TreeCardinalityNative.gradeAt, found, one]
      exact same_singleton_fiber grades nativeGrade leftAt rightAt
  · intro state inside
    change state.val < owned.shapes.len.val at inside
    let indexed : TreeAutomataNative.State machine := ⟨state.val, width ▸ inside⟩
    have inRows : indexed.val < certificate.cardinalities.val.length := grades.1.symm ▸ indexed.isLt
    have live : TreeCardinalityNative.gradeAt certificate.cardinalities.val indexed.val ≠ .Empty := by
      simpa [TreeCardinalityNative.gradeAt, List.getElem?_eq_getElem inRows] using
        inhabited _ (List.getElem_mem inRows)
    obtain ⟨value, evaluated⟩ : ∃ value, model.run value = indexed := by
      let fiber := RwLog.Optimized.TreeAutomata.CardinalityCertificate.fiber model indexed
      change fiber.Nonempty
      have exactGrade := grades.2 indexed
      unfold TreeCardinalityNative.stateGrades at exactGrade
      generalize gradeAt : TreeCardinalityNative.gradeAt certificate.cardinalities.val indexed.val =
        grade at live exactGrade
      cases grade with
      | Empty => exact (live rfl).elim
      | One =>
        obtain ⟨value, unique⟩ := exactGrade
        change fiber = {value} at unique
        rw [unique]
        exact Set.singleton_nonempty _
      | FiniteMany => exact ⟨_, exactGrade.2.choose_spec.1⟩
      | Infinite => exact (show fiber.Infinite from exactGrade).nonempty
    exact ⟨value, (congrArg Fin.val evaluated).symm⟩
  · intro a b value first second
    exact UScalar.eq_of_val_eq (first.trans second.symm)

end RwLogVerified.GroundAutomaton
