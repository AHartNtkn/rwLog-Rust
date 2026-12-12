import RwLogVerified.RecurrenceCertificate
import RwLogVerified.TableScan

/-! Exact interpretation of the atomic guard decisions used by family and table certificates. -/

namespace RwLogVerified.GroundCertificate

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (RawTerm RawSpan RawExpr ExprAt TermAt returnedBind sourceRel sourceSpan rawPattern)
open TableScan (read_vec row_read)
open SortEncode (spelling sourceCase sourceExcluded sourceRest sourceDeclaration)

abbrev NumericSort := rwlog_sorts.sort_input.SortDef

def decodeName (spell : Nat → Sym) (code : Option Nat) : Sym := spell (code.getD 0)

structure ScopeAt (tape : source.SourceTape) (scope : ground.Scope)
    (spell : Nat → Sym) (S : Sorts) : Prop where
  expressions : tape.expressions.val = scope.input.instructions.val
  terms : tape.terms.val = scope.input.terms.val
  guards : tape.guards.val = scope.input.guards.val
  spells : ∀ id : Usize, ∀ label, tape.symbols.val[id.val]? = some label → spell id.val = label
  distinct : Function.Injective spell
  sorts : scope.sorts.val.map (sourceDeclaration (decodeName spell)) = S

private theorem scanned {α β : Type} {values : List α} {test : α → Option β}
    {fallback : β} {body : Usize → Result (ControlFlow Usize β)} {start : Usize} {out : β}
    (step : ∀ i result, body i = .ok result →
      match values[i.val]? with
      | none => result = .done fallback
      | some item =>
        match test item with
        | some answer => result = .done answer
        | none => ∃ next, result = .cont next ∧ next.val = i.val + 1)
    (run : loop body start = .ok out) :
    out = ((values.drop start.val).findSome? test).getD fallback := by
  generalize sizeAt : values.length - start.val = size
  induction size using Nat.strong_induction_on generalizing start with
  | h size ih =>
    unfold loop at run
    obtain ⟨result, ran, tail⟩ := returnedBind run
    have tick := step start result ran
    cases read : values[start.val]? with
    | none =>
      have exhausted := List.getElem?_eq_none_iff.mp read
      simp [read] at tick
      subst result
      simp only at tail
      have empty := List.drop_eq_nil_iff.mpr exhausted
      simpa [empty] using (Result.ok_injective tail).symm
    | some item =>
      have inside := (List.getElem?_eq_some_iff.mp read).choose
      have suffix : values.drop start.val = item :: values.drop (start.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, (List.getElem?_eq_some_iff.mp read).choose_spec]
      rw [read] at tick
      rw [suffix, List.findSome?_cons]
      cases evaluated : test item with
      | some answer =>
        simp only [evaluated] at tick
        subst result
        exact (Result.ok_injective tail).symm
      | none =>
        simp only [evaluated] at tick
        obtain ⟨next, rfl, moved⟩ := tick
        rw [← moved]
        exact ih (values.length - next.val) (by omega) tail rfl

private theorem advance_one {i next : Usize} (run : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have addition := UScalar.add_equiv i 1#usize
  rw [run] at addition
  exact addition.2.1

private theorem findSome_true {α : Type} {items : List α} {p : α → Prop} [DecidablePred p] :
    (items.findSome? (fun x => if p x then some true else none)).getD false = true ↔
      ∃ x ∈ items, p x := by
  induction items with
  | nil => simp
  | cons item tail ih =>
    by_cases good : p item <;> simp [good, ih]

private theorem excludes_atom {excluded : Slice (Usize × Usize)} {atom : Usize} {out : Bool}
    (run : ground.excludes_atom excluded atom = .ok out) :
    out = true ↔ (atom, 0#usize) ∈ excluded.val := by
  let test : Usize × Usize → Option Bool := fun x =>
    if x.1 = atom ∧ x.2 = 0#usize then some true else none
  have result := scanned (values := excluded.val) (test := test) (fallback := false)
    (start := 0#usize) (body := ground.excludes_atom_loop.body excluded atom) ?_ run
  · rw [result]
    simp only [test, findSome_true]
    constructor
    · rintro ⟨⟨head, arity⟩, member, rfl, rfl⟩
      exact member
    · intro member
      exact ⟨_, member, rfl, rfl⟩
  · intro i result accepted
    unfold ground.excludes_atom_loop.body at accepted
    dsimp only at accepted
    split at accepted
    · obtain ⟨⟨head, arity⟩, read, step⟩ := returnedBind accepted
      rw [row_read read]
      change (if head = atom then
          if arity = 0#usize then ok (done true) else do
            let next ← i + 1#usize
            ok (cont next)
        else do let next ← i + 1#usize; ok (cont next)) = .ok result at step
      dsimp only
      by_cases same : head = atom <;> by_cases zero : arity = 0#usize
      all_goals simp only [same, zero, test, and_true, and_false, ite_true, ite_false] at step ⊢
      · exact (Result.ok_injective step).symm
      all_goals
        obtain ⟨next, moved, finished⟩ := returnedBind step
        exact ⟨next, (Result.ok_injective finished).symm, advance_one moved⟩
    · rename_i outside
      have beyond : excluded.val.length ≤ i.val := by scalar_tac
      rw [List.getElem?_eq_none_iff.mpr beyond]
      exact (Result.ok_injective accepted).symm

private theorem case_accepts {defn : NumericSort} {atom : Usize} {out : Bool}
    (run : ground.case_accepts defn atom = .ok out) :
    out = true ↔ ∃ c ∈ defn.cases.val, c.1 = atom ∧ c.2.val = [] := by
  let test : SortTransfer.NumericCase → Option Bool := fun x =>
    if x.1 = atom ∧ x.2.val.isEmpty = true then some true else none
  have result := scanned (values := defn.cases.val) (test := test) (fallback := false)
    (start := 0#usize) (body := ground.case_accepts_loop.body defn atom) ?_ run
  · rw [result]
    simpa [test] using
      (findSome_true (items := defn.cases.val) (p := fun x => x.1 = atom ∧ x.2.val.isEmpty = true))
  · intro i result accepted
    unfold ground.case_accepts_loop.body at accepted
    dsimp only at accepted
    split at accepted
    · obtain ⟨⟨head, args⟩, read, step⟩ := returnedBind accepted
      rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at read
      have atIndex := row_read read
      change defn.cases.val[i.val]? = some (head, args) at atIndex
      rw [atIndex]
      change (if head = atom then do
          let b ← alloc.vec.Vec.is_empty args
          if b then ok (done true) else do
            let next ← i + 1#usize
            ok (cont next)
        else do let next ← i + 1#usize; ok (cont next)) = .ok result at step
      dsimp only
      by_cases same : head = atom
      · by_cases empty : args.val = []
        · simp [alloc.vec.Vec.is_empty, same, empty] at step
          simpa [test, same, empty] using step.symm
        · simp [alloc.vec.Vec.is_empty, same, empty] at step
          obtain ⟨next, moved, finished⟩ := returnedBind step
          simpa [test, same, empty] using
            (show ∃ n, result = .cont n ∧ n.val = i.val + 1 from
              ⟨next, (Result.ok_injective finished).symm, advance_one moved⟩)
      · simp only [same, ite_false] at step
        obtain ⟨next, moved, finished⟩ := returnedBind step
        simpa [test, same] using
          (show ∃ n, result = .cont n ∧ n.val = i.val + 1 from
            ⟨next, (Result.ok_injective finished).symm, advance_one moved⟩)
    · rename_i outside
      have beyond : defn.cases.val.length ≤ i.val := by scalar_tac
      rw [List.getElem?_eq_none_iff.mpr beyond]
      exact (Result.ok_injective accepted).symm

private theorem default_accepts {defn : NumericSort} {atom : Usize} {out : Bool}
    (run : ground.default_accepts defn atom = .ok out) :
    out = true ↔ ∃ ex arg, defn.rest = some (ex, arg) ∧ (atom, 0#usize) ∉ ex.val := by
  unfold ground.default_accepts at run
  cases found : defn.rest with
  | none => simp [found] at run; simp [run]
  | some item =>
    obtain ⟨ex, arg⟩ := item
    rw [found] at run
    obtain ⟨excluded, tested, returned⟩ := returnedBind run
    have correct := excludes_atom tested
    rw [Runtime.Term.deref_list] at correct
    have result := Result.ok_injective returned
    cases excluded <;> simp_all

private def localMem (defn : NumericSort) (atom : Usize) : Prop :=
  (∃ c ∈ defn.cases.val, c.1 = atom ∧ c.2.val = []) ∨
    ∃ ex arg, defn.rest = some (ex, arg) ∧ (atom, 0#usize) ∉ ex.val

private theorem sort_contains {sorts : Slice (Usize × NumericSort)} {sortId atom : Usize} {out : Bool}
    (run : ground.sort_contains sorts sortId atom = .ok out) :
    out = true ↔ ∃ defn, sorts.val.lookup sortId = some defn ∧ localMem defn atom := by
  have worker : ∀ i result, ground.sort_contains_loop.body sorts sortId atom i = .ok result →
      match sorts.val[i.val]? with
      | none => result = .done false
      | some (label, defn) =>
        if label = sortId then ∃ b, result = .done b ∧ (b = true ↔ localMem defn atom)
        else ∃ next, result = .cont next ∧ next.val = i.val + 1 := by
    intro i result accepted
    unfold ground.sort_contains_loop.body at accepted
    dsimp only at accepted
    split at accepted
    · obtain ⟨⟨label, defn⟩, read, next⟩ := returnedBind accepted
      rw [row_read read]
      change (if label = sortId then do
          let b ← ground.case_accepts defn atom
          if b then ok (done true) else do
            let other ← ground.default_accepts defn atom
            ok (done other)
        else do let after ← i + 1#usize; ok (cont after)) = .ok result at next
      dsimp only
      split
      · rename_i same
        simp only [same, ite_true] at next
        obtain ⟨explicit, byCase, tail⟩ := returnedBind next
        have correct := case_accepts byCase
        cases explicit with
        | true =>
          exact ⟨true, (Result.ok_injective tail).symm, by simp [localMem, ← correct]⟩
        | false =>
          obtain ⟨otherwise, byDefault, finish⟩ := returnedBind tail
          exact ⟨otherwise, (Result.ok_injective finish).symm,
            by simp only [localMem, ← correct, Bool.false_eq_true, false_or]; exact default_accepts byDefault⟩
      · rename_i different
        simp only [different, ite_false] at next
        obtain ⟨after, moved, finished⟩ := returnedBind next
        exact ⟨after, (Result.ok_injective finished).symm, advance_one moved⟩
    · rename_i outside
      have beyond : sorts.val.length ≤ i.val := by scalar_tac
      rw [List.getElem?_eq_none_iff.mpr beyond]
      exact (Result.ok_injective accepted).symm
  classical
  let test : Usize × NumericSort → Option Bool := fun row =>
    if row.1 = sortId then some (decide (localMem row.2 atom)) else none
  have result := scanned (values := sorts.val) (test := test) (fallback := false)
    (start := 0#usize) (body := ground.sort_contains_loop.body sorts sortId atom) ?_ run
  · rw [result]
    have mapped : ∀ rows : List (Usize × NumericSort),
        rows.findSome? test = (rows.lookup sortId).map (fun defn => decide (localMem defn atom)) := by
      intro rows
      induction rows with
      | nil => rfl
      | cons item tail ih =>
        obtain ⟨label, defn⟩ := item
        by_cases same : label = sortId
        · subst label; simp [test]
        · have unequal : (sortId == label) = false := beq_false_of_ne (Ne.symm same)
          simp [test, List.lookup, same, unequal, ih]
    change ((sorts.val.findSome? test).getD false = true) ↔ _
    rw [mapped]
    cases sorts.val.lookup sortId <;> simp
  · intro i result accepted
    have step := worker i result accepted
    cases read : sorts.val[i.val]? with
    | none => simpa [read] using step
    | some item =>
      obtain ⟨label, defn⟩ := item
      by_cases same : label = sortId
      · obtain ⟨b, atTick, exactly⟩ : ∃ b, result = .done b ∧ (b = true ↔ localMem defn atom) := by
          simpa [read, same] using step
        have equal : b = decide (localMem defn atom) := by cases b <;> simp_all
        simp [test, same, atTick, equal]
      · simpa [read, test, same] using step

private theorem atomic_mem {S : Sorts} {label atom : Sym} :
    S.Mem label (.sym atom) ↔ ∃ defn, S.lookup label = some defn ∧
      ((defn.caseOf atom 0).isSome ∨
        ∃ ex arg, defn.rest = some (ex, arg) ∧ (atom, 0) ∉ ex) := by
  constructor
  · intro member
    cases member with
    | case found head chosen children =>
      simp only [Term.spine, Option.some.injEq, Prod.mk.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      exact ⟨_, found, Or.inl (by rw [← List.length_nil (α := GTerm), chosen]; rfl)⟩
    | rest found head skipped otherwise allowed children =>
      simp only [Term.spine, Option.some.injEq, Prod.mk.injEq] at head
      obtain ⟨rfl, rfl⟩ := head
      exact ⟨_, found, Or.inr ⟨_, _, otherwise, allowed⟩⟩
  · rintro ⟨defn, found, accepted⟩
    cases chosen : defn.caseOf atom 0 with
    | some args =>
      exact .case found (rfl : (Term.sym atom : GTerm).spine = some (atom, [])) chosen
        (by simp)
    | none =>
      simp only [chosen, Option.isSome_none, Bool.false_eq_true, false_or] at accepted
      obtain ⟨ex, arg, otherwise, allowed⟩ := accepted
      exact .rest found (rfl : (Term.sym atom : GTerm).spine = some (atom, [])) chosen otherwise allowed
        (by simp)

private theorem same_code {spell : Nat → Sym} (distinct : Function.Injective spell) {a b : Usize} :
    spell a.val = spell b.val ↔ a = b :=
  ⟨fun same => UScalar.eq_of_val_eq (distinct same), fun same => congrArg (fun i : Usize => spell i.val) same⟩

private theorem decoded_lookup (spell : Nat → Sym) (distinct : Function.Injective spell)
    (sortId : Usize) (sorts : List (Usize × NumericSort)) :
    (sorts.map (sourceDeclaration (decodeName spell))).lookup (spell sortId.val) =
      (sorts.lookup sortId).map (fun defn => (sourceDeclaration (decodeName spell) (sortId, defn)).2) := by
  induction sorts with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨label, defn⟩ := row
    by_cases same : sortId = label
    · subst label
      simp [sourceDeclaration, spelling, decodeName]
    · have different : spell sortId.val ≠ spell label.val := fun eq => same ((same_code distinct).mp eq)
      have spellingNe : (spell sortId.val == spell label.val) = false := beq_false_of_ne different
      have codeNe : (sortId == label) = false := beq_false_of_ne same
      simpa [sourceDeclaration, spelling, decodeName, List.lookup, spellingNe, codeNe] using ih

private theorem decoded_local (spell : Nat → Sym) (distinct : Function.Injective spell)
    (sortId atom : Usize) (defn : NumericSort) :
    let decoded := (sourceDeclaration (decodeName spell) (sortId, defn)).2
    ((decoded.caseOf (spell atom.val) 0).isSome ∨
      ∃ ex arg, decoded.rest = some (ex, arg) ∧ (spell atom.val, 0) ∉ ex) ↔
      localMem defn atom := by
  have code := @same_code spell distinct
  have arity {n : Usize} : n.val = 0 ↔ n = 0#usize := by
    exact ⟨fun eq => UScalar.eq_of_val_eq eq, fun eq => congrArg (fun n : Usize => n.val) eq⟩
  have matching :
      (∃ row ∈ defn.cases.val,
        (sourceCase (decodeName spell) row).1 = spell atom.val ∧
          (sourceCase (decodeName spell) row).2.length = 0) ↔
        ∃ row ∈ defn.cases.val, row.1 = atom ∧ row.2.val = [] := by
    simp [sourceCase, spelling, decodeName, code]
  have explicit :
      ((defn.cases.val.map (sourceCase (decodeName spell))).find?
        fun c => c.1 = spell atom.val ∧ c.2.length = 0).isSome ↔
        ∃ row ∈ defn.cases.val, row.1 = atom ∧ row.2.val = [] := by
    rw [List.find?_isSome]
    simpa only [List.mem_map, decide_eq_true_eq, exists_exists_and_eq_and] using matching
  have otherwise :
      (∃ ex arg, defn.rest.map (sourceRest (decodeName spell)) = some (ex, arg) ∧
        (spell atom.val, 0) ∉ ex) ↔
      ∃ ex arg, defn.rest = some (ex, arg) ∧ (atom, 0#usize) ∉ ex.val := by
    cases found : defn.rest with
    | none => simp
    | some rest =>
      obtain ⟨ex, arg⟩ := rest
      have excluded : (spell atom.val, 0) ∈ ex.val.map (sourceExcluded (decodeName spell)) ↔
          (atom, 0#usize) ∈ ex.val := by
        rw [List.mem_map]
        constructor
        · rintro ⟨⟨head, count⟩, member, equal⟩
          simp only [sourceExcluded, spelling, decodeName, Option.getD_some, Prod.mk.injEq, code, arity] at equal
          obtain ⟨rfl, rfl⟩ := equal
          exact member
        · intro member
          exact ⟨_, member, rfl⟩
      simp [sourceRest, excluded]
  unfold sourceDeclaration SortDef.caseOf localMem
  simp only [Option.isSome_map]
  exact or_congr explicit otherwise

private theorem sort_correct {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {S : Sorts} (sourceAt : ScopeAt tape scope spell S) {sortId atom : Usize} {out : Bool}
    (run : ground.sort_contains scope.sorts sortId atom = .ok out) :
    out = true ↔ S.Mem (spell sortId.val) (.sym (spell atom.val)) := by
  rw [sort_contains run, atomic_mem, ← sourceAt.sorts, decoded_lookup spell sourceAt.distinct]
  cases found : scope.sorts.val.lookup sortId with
  | none => simp
  | some defn => simpa using (decoded_local spell sourceAt.distinct sortId atom defn).symm

private theorem symbol_read {input : machine.Input} {position id : Usize}
    (checked : ground.symbol input position = .ok (some id)) :
    input.terms.val[position.val]? = some (1#u8, id, 0#usize) := by
  simp only [ground.symbol, read_vec, bind_ok] at checked
  cases found : input.terms.val[position.val]? with
  | none => simp [found] at checked
  | some actual =>
    obtain ⟨tag, symbol, rest⟩ := actual
    simp only [found] at checked
    by_cases tagAt : tag = 1#u8 <;> by_cases empty : rest = 0#usize <;>
      simp_all [source.SYMBOL]

private theorem guard_correct {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {S : Sorts} (sourceAt : ScopeAt tape scope spell S) {position : Usize} {term : RawTerm}
    (typed : TermAt tape.symbols tape.terms position term) {out : Bool}
    (run : ground.guard scope position = .ok (some out)) (σ : Nat → GTerm) :
    out = true ↔ (rawPattern term).bind σ ∈ S.interp := by
  simp only [ground.guard, read_vec, bind_ok] at run
  cases read : scope.input.terms.val[position.val]? with
  | none => simp [read] at run
  | some row =>
    obtain ⟨tag, head, tail⟩ := row
    rw [read] at run
    change (match tag with
      | 2#uscalar => do
        let nameAt ← ground.symbol scope.input head
        match nameAt with
        | none => ok none
        | some sortId =>
          let atomAt ← ground.symbol scope.input tail
          match atomAt with
          | none => ok none
          | some atom =>
            let accepted ← ground.sort_contains scope.sorts sortId atom
            ok (some accepted)
      | _ => ok none) = .ok (some out) at run
    split at run
    · obtain ⟨one, first, next⟩ := returnedBind run
      cases one with
      | none => simp at next
      | some sortId =>
        obtain ⟨two, second, last⟩ := returnedBind next
        cases two with
        | none => simp at last
        | some atom =>
          obtain ⟨accepted, checked, exactOut⟩ := returnedBind last
          have same : accepted = out := Option.some.inj (Result.ok_injective exactOut)
          subst accepted
          obtain ⟨lhs, rhs, rfl, leftAt, rightAt⟩ := RecurrenceCertificate.application_at typed
            (sourceAt.terms.symm ▸ read)
          obtain ⟨label, rfl, spelledLabel⟩ := RecurrenceCertificate.symbol_at leftAt
            (sourceAt.terms.symm ▸ symbol_read first)
          obtain ⟨data, rfl, spelledData⟩ := RecurrenceCertificate.symbol_at rightAt
            (sourceAt.terms.symm ▸ symbol_read second)
          simpa [rawPattern, Term.bind, Sorts.interp, Sorts.Holds,
            sourceAt.spells _ _ spelledLabel, sourceAt.spells _ _ spelledData] using
            sort_correct sourceAt checked
    · simp at run

private theorem guards_correct {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {S : Sorts} (sourceAt : ScopeAt tape scope spell S) {span : RawSpan}
    {left right : Usize} {window : source.Window}
    (typed : SourceCertificate.SpanAt tape span left right window)
    {out : Bool} (run : ground.guards_hold scope window = .ok (some out)) (σ : Nat → GTerm) :
    out = true ↔ ∀ c ∈ (sourceSpan span).c, c.bind σ ∈ S.interp := by
  unfold ground.guards_hold at run
  have ordered := typed.window.1
  have bounded := typed.window.2.1
  have width := typed.window.2.2
  split at run
  · simp at run
  dsimp only at run
  split at run
  · simp at run
  let good (i : Usize) := ∀ (j : Nat) (guard : RawTerm),
    i.val ≤ window.first.val + j → span.c.val[j]? = some guard → (rawPattern guard).bind σ ∈ S.interp
  have suffix (i : Usize) (unresolved : Bool) (lower : window.first.val ≤ i.val)
      (checked : ground.guards_hold_loop scope.input.terms scope.input.instructions scope.input.guards
        scope.input.bodies scope.input.root scope.sorts window.end i unresolved = .ok (some out)) :
      (unresolved = true → out = false) ∧ (out = true ↔ good i) := by
    generalize remain : window.end.val - i.val = size
    induction size using Nat.strong_induction_on generalizing i unresolved with
    | h size ih =>
      unfold ground.guards_hold_loop loop at checked
      obtain ⟨tick, ran, rest⟩ := returnedBind checked
      change ground.guards_hold_loop.body scope.input.terms scope.input.instructions scope.input.guards
        scope.input.bodies scope.input.root scope.sorts window.end i unresolved = .ok tick at ran
      unfold ground.guards_hold_loop.body at ran
      split at ran
      · rename_i before
        have inside : i.val < window.end.val := by scalar_tac
        let j := i.val - window.first.val
        have offset : window.first.val + j = i.val := by omega
        have existsGuard : j < span.c.val.length := by omega
        have found : span.c.val[j]? = some span.c.val[j] := List.getElem?_eq_getElem existsGuard
        obtain ⟨handle, read, termAt⟩ := typed.terms j _ (Nat.zero_le _) found
        obtain ⟨actual, readGuard, tail⟩ := returnedBind ran
        rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize] at readGuard
        have observed := row_read readGuard
        change scope.input.guards.val[i.val]? = some actual at observed
        rw [← sourceAt.guards, ← offset] at observed
        obtain rfl := Option.some.inj (observed.symm.trans read)
        obtain ⟨verdict, verified, transition⟩ := returnedBind tail
        cases verdict with
        | none =>
          obtain ⟨next, moved, continued⟩ := returnedBind transition
          obtain rfl := (Result.ok_injective continued).symm
          have after := advance_one moved
          obtain ⟨negative, checkedSuffix⟩ :=
            ih (window.end.val - next.val) (by omega) next true (by omega) rest rfl
          have output := negative rfl
          refine ⟨fun _ => output, ?_⟩
          rw [output, Bool.false_eq_true, false_iff]
          intro all
          exact Bool.false_ne_true (output ▸ checkedSuffix.mpr (by
            intro k guard atIndex selected
            exact all k guard (by omega) selected))
        | some decision =>
          have decisionAt := guard_correct sourceAt termAt verified σ
          cases decision with
          | false =>
            obtain rfl := (Result.ok_injective transition).symm
            have output : out = false := (Option.some.inj (Result.ok_injective rest)).symm
            refine ⟨fun _ => output, ?_⟩
            rw [output, Bool.false_eq_true, false_iff]
            intro all
            exact Bool.false_ne_true (decisionAt.mpr (all j _ offset.ge found))
          | true =>
            obtain ⟨next, moved, continued⟩ := returnedBind transition
            obtain rfl := (Result.ok_injective continued).symm
            have after := advance_one moved
            obtain ⟨negative, checkedSuffix⟩ :=
              ih (window.end.val - next.val) (by omega) next unresolved (by omega) rest rfl
            refine ⟨negative, ?_⟩
            rw [checkedSuffix]
            refine ⟨?_, ?_⟩
            · intro all k guard atIndex selected
              by_cases same : k = j
              · subst k
                obtain rfl := Option.some.inj (selected.symm.trans found)
                exact decisionAt.mp rfl
              · exact all k guard (by omega) selected
            · intro all k guard atIndex selected
              exact all k guard (by omega) selected
      · rename_i finished
        cases unresolved with
        | true =>
          obtain rfl := (Result.ok_injective ran).symm
          simp at rest
        | false =>
          obtain rfl := (Result.ok_injective ran).symm
          have output : out = true := (Option.some.inj (Result.ok_injective rest)).symm
          refine ⟨by simp, ?_⟩
          rw [output]
          simp only [eq_self, true_iff]
          intro j guard atIndex selected
          have within := (List.getElem?_eq_some_iff.mp selected).choose
          have beyond : window.end.val ≤ i.val := by scalar_tac
          omega
  rw [(suffix window.first false (Nat.le_refl _) run).2]
  constructor
  · intro hold c member
    obtain ⟨g, stored, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp stored
    exact hold i g (by omega) read
  · intro hold i c _ read
    exact hold (rawPattern c) (List.mem_map.mpr ⟨c, List.mem_of_getElem? read, rfl⟩)

private theorem seed_receipt {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {S : Sorts} (sourceAt : ScopeAt tape scope spell S) {position : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) {seed : ground.Seed}
    (checked : ground.seed scope position = .ok seed) (supported : seed ≠ .Unsupported) :
    ∃ span left right window out, expr = .Span span ∧ SourceCertificate.SpanAt tape span left right window ∧
      ground.guards_hold scope window = .ok (some out) ∧
      (if out then ∃ a b, seed = .Pair a b ∧ ground.symbol scope.input left = .ok (some a) ∧
        ground.symbol scope.input right = .ok (some b) else seed = .Empty) := by
  simp only [ground.seed, read_vec, bind_ok, ← sourceAt.expressions] at checked
  cases typed with
  | @span _ span left right window record shape =>
    rw [record] at checked
    obtain ⟨answer, ran, more⟩ := returnedBind checked
    cases answer with
    | none => exact (supported (Result.ok_injective more).symm).elim
    | some out =>
      refine ⟨span, left, right, window, out, rfl, shape, ran, ?_⟩
      cases out with
      | false => exact (Result.ok_injective more).symm
      | true =>
        obtain ⟨first, leftRead, next⟩ := returnedBind more
        obtain ⟨last, rightRead, ends⟩ := returnedBind next
        cases first with
        | none => exact (supported (Result.ok_injective ends).symm).elim
        | some a =>
          cases last with
          | none => exact (supported (Result.ok_injective ends).symm).elim
          | some b => exact ⟨a, b, (Result.ok_injective ends).symm, leftRead, rightRead⟩
  | _ => simp_all

theorem empty_meaning {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {S : Sorts} (sourceAt : ScopeAt tape scope spell S) {position : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) (checked : ground.seed scope position = .ok .Empty)
    (rho : Name → PRel) : denoteAt S.interp rho (sourceRel expr) = ∅ := by
  obtain ⟨span, left, right, window, out, rfl, shape, verdict, exactSeed⟩ :=
    seed_receipt sourceAt typed checked (by intro impossible; cases impossible)
  cases out with
  | true => simp at exactSeed
  | false =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨a, b⟩ ⟨σ, _, _, allowed⟩
    exact Bool.false_ne_true ((guards_correct sourceAt shape verdict σ).mpr allowed)

theorem pair_meaning {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {S : Sorts} (sourceAt : ScopeAt tape scope spell S) {position a b : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) (checked : ground.seed scope position = .ok (.Pair a b))
    (rho : Name → PRel) :
    denoteAt S.interp rho (sourceRel expr) = {(.sym (spell a.val), .sym (spell b.val))} := by
  obtain ⟨span, left, right, window, out, rfl, shape, verdict, exactSeed⟩ :=
    seed_receipt sourceAt typed checked (by intro impossible; cases impossible)
  cases out with
  | false => simp at exactSeed
  | true =>
    obtain ⟨first, last, same, leftRead, rightRead⟩ := exactSeed
    obtain ⟨rfl, rfl⟩ := ground.Seed.Pair.inj same
    obtain ⟨lhs, lhsAt, leftAt⟩ := RecurrenceCertificate.symbol_at shape.lhs
      (sourceAt.terms.symm ▸ symbol_read leftRead)
    obtain ⟨rhs, rhsAt, rightAt⟩ := RecurrenceCertificate.symbol_at shape.rhs
      (sourceAt.terms.symm ▸ symbol_read rightRead)
    ext ⟨u, v⟩
    simp only [sourceRel, denoteAt, sourceSpan, lhsAt, rhsAt, Span.denAt, rawPattern,
      Set.mem_ofPred_eq, Term.bind, Set.mem_singleton_iff, Prod.mk.injEq,
      sourceAt.spells _ _ leftAt, sourceAt.spells _ _ rightAt]
    refine ⟨fun ⟨_, lhsEq, rhsEq, _⟩ => ⟨lhsEq, rhsEq⟩, ?_⟩
    intro same
    let σ : Nat → GTerm := fun _ => .sym lhs
    exact ⟨σ, same.1, same.2, (guards_correct sourceAt shape verdict σ).mp rfl⟩

end RwLogVerified.GroundCertificate
