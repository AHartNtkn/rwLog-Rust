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
  simp only [ground.term_state, read_slice, bind_ok, Runtime.Term.deref_list]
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

theorem empty_member {input : machine.Input} {automaton : ground.Automaton} {S : Sorts}
    {sortId argument : Usize} {answer : Bool} {label : String} {value : GTerm}
    (empty : ground.empty input = .ok automaton) (declared : S = [])
    (ran : ground.member automaton sortId argument = .ok (some answer)) :
    answer = true ↔ S.Mem label value := by
  unfold ground.empty at empty
  obtain ⟨_, _, returned⟩ := returnedBind empty
  obtain rfl := (Result.ok_injective returned).symm
  have no : ¬ S.Mem label value := by
    intro h
    cases h <;> simp_all
  have answerAt : answer = false := by
    simpa [ground.member, TableScan.read_vec, alloc.vec.Vec.new] using ran.symm
  simp [answerAt, no]

theorem prepared_member {input : machine.Input} {tape : source.SourceTape}
    {declarations : Slice GroundIndex.RawDeclaration} {count : Usize}
    {owned : rwlog_sorts.sort_wellformed.OwnedCertificate} {automaton : ground.Automaton}
    {nm : Option Nat → Sym} {encoded : Slice rwlog_sorts.sort_decision.Declaration} {S : Sorts}
    {accepting : Slice Bool} {certificate : rwlog_sorts.sort_wellformed.Certificate}
    {limits : rwlog_sorts.sort_wellformed.Limits}
    (injective : Function.Injective nm)
    (names : ∀ i label, tape.symbols.val[i]? = some label → nm (some i) = label)
    (bounded : count.val = tape.symbols.val.length)
    (terms : input.terms.deref = tape.terms)
    (sorts : SortDecision.SortsAt nm encoded S)
    (declarationNames : encoded.val.map (fun row => row.name.val) =
      declarations.val.map (fun row => row.1.val))
    (witness : owned.view accepting = .ok certificate)
    (accepted : SortWellFormedNative.CertificateAt nm encoded certificate limits)
    (prepared : ground.prepare input declarations count owned = .ok automaton)
    {sortId argument : Usize} {label : String} {term : RawTerm} {answer : Bool}
    (spelled : tape.symbols.val[sortId.val]? = some label)
    (typed : TermAt tape.symbols tape.terms argument term)
    (ran : ground.member automaton sortId argument = .ok (some answer)) (σ : Nat → GTerm) :
    answer = true ↔ S.Mem label ((rawPattern term).bind σ) := by
  obtain ⟨largest, checked, _⟩ := accepted
  obtain ⟨symbolsAt, defaultAt, appsAt, _, shapesAt, columnsAt, _, _, _⟩ :=
    Gate.owned_view_tables witness
  unfold ground.prepare at prepared
  obtain ⟨atoms, atomRun, named⟩ := returnedBind prepared
  obtain ⟨nameIndex, indexRun, collected⟩ := returnedBind named
  obtain ⟨members, memberRun, walked⟩ := returnedBind collected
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
  have indexAt := (GroundIndex.declaration_index_exact indexRun).2 sortId.val
    (by rw [bounded]; exact (List.getElem?_eq_some_iff.mp spelled).choose)
  have membersAt : members.val = certificate.states.columns.val.map (·.member) := by
    rw [GroundIndex.member_columns_exact memberRun, columnsAt, Runtime.Term.deref_list]
  refine GroundMember.member_exact checked sorts injective declarationNames indexAt membersAt
    (names _ _ spelled) ?_ ran
  intro state read
  obtain ⟨value, meaning, evaluated⟩ := cache read typed
  rw [meaning σ]
  exact evaluated

end RwLogVerified.GroundAutomaton
