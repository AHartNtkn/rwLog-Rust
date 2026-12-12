import RwLogVerified.RecurrenceCertificate
import RwLogVerified.TableScan
import RwLogVerified.SourceIndex

/-! Exact interpretation of the ground guard decisions used by family and table certificates. -/

namespace RwLogVerified.GroundCertificate

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (RawTerm RawSpan RawExpr TermRecord ExprAt TermAt returnedBind sourceRel sourceSpan rawPattern)
open TableScan (read_vec row_read)

structure ScopeAt (tape : source.SourceTape) (scope : ground.Scope)
    (spell : Nat → Sym) (key : Nat → GTerm) (S : Sorts) : Prop where
  expressions : tape.expressions.val = scope.input.instructions.val
  terms : tape.terms.val = scope.input.terms.val
  guards : tape.guards.val = scope.input.guards.val
  spells : ∀ id : Usize, ∀ label, tape.symbols.val[id.val]? = some label → spell id.val = label
  distinct : Function.Injective spell
  key_injective : Function.Injective key
  keys : ∀ i, scope.input.term_ground.val[i]? = some true ↔
    SourceIndex.GroundAt scope.input.terms.val spell i (key i)
  key_at : ∀ i term, SourceIndex.GroundAt scope.input.terms.val spell i term → key i = term
  member : ∀ {sortId argument : Usize} {label : String} {term : RawTerm} {answer : Bool},
    tape.symbols.val[sortId.val]? = some label → TermAt tape.symbols tape.terms argument term →
    ground.member scope.automaton sortId argument = .ok (some answer) →
    ∀ σ : Nat → GTerm, answer = true ↔ S.Mem label ((rawPattern term).bind σ)

private theorem advance_one {i next : Usize} (run : (i + 1#usize : Result Usize) = .ok next) :
    next.val = i.val + 1 := by
  have addition := UScalar.add_equiv i 1#usize
  rw [run] at addition
  exact addition.2.1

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

theorem ground_pattern {symbols : Slice String} {records : Slice TermRecord} {spell : Nat → Sym}
    (spells : ∀ (id : Usize) label, symbols.val[id.val]? = some label → spell id.val = label)
    {position : Usize} {raw : RawTerm} {term : GTerm}
    (typed : TermAt symbols records position raw)
    (ground : SourceIndex.GroundAt records.val spell position.val term) (σ : Nat → GTerm) :
    (rawPattern raw).bind σ = term := by
  induction typed generalizing term with
  | var read =>
    cases ground with
    | sym other | app other _ _ _ _ => cases Option.some.inj (read.symm.trans other)
  | sym read named =>
    cases ground with
    | sym other =>
      cases Option.some.inj (read.symm.trans other)
      simp only [rawPattern, Term.bind, spells _ _ named]
    | app other _ _ _ _ => cases Option.some.inj (read.symm.trans other)
  | app read _ _ _ _ ihLeft ihRight =>
    cases ground with
    | sym other => cases Option.some.inj (read.symm.trans other)
    | app other _ _ left right =>
      cases Option.some.inj (read.symm.trans other)
      simp only [rawPattern, Term.bind, ihLeft left, ihRight right]

private theorem guard_correct {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {key : Nat → GTerm} {S : Sorts} (sourceAt : ScopeAt tape scope spell key S)
    {position : Usize} {term : RawTerm}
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
        | some sortId => ground.member scope.automaton sortId tail
      | _ => ok none) = .ok (some out) at run
    split at run
    · obtain ⟨one, first, next⟩ := returnedBind run
      cases one with
      | none => simp at next
      | some sortId =>
        obtain ⟨lhs, rhs, rfl, leftAt, rightAt⟩ := RecurrenceCertificate.application_at typed
          (sourceAt.terms.symm ▸ read)
        obtain ⟨label, rfl, spelledLabel⟩ := RecurrenceCertificate.symbol_at leftAt
          (sourceAt.terms.symm ▸ symbol_read first)
        simpa [rawPattern, Term.bind, Sorts.interp, Sorts.Holds] using
          sourceAt.member spelledLabel rightAt next σ
    · simp at run

private theorem guards_correct {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {key : Nat → GTerm} {S : Sorts} (sourceAt : ScopeAt tape scope spell key S) {span : RawSpan}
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
        scope.input.bodies scope.input.root scope.input.term_order scope.input.term_ground
        scope.automaton window.end i unresolved = .ok (some out)) :
      (unresolved = true → out = false) ∧ (out = true ↔ good i) := by
    generalize remain : window.end.val - i.val = size
    induction size using Nat.strong_induction_on generalizing i unresolved with
    | h size ih =>
      unfold ground.guards_hold_loop loop at checked
      obtain ⟨tick, ran, rest⟩ := returnedBind checked
      change ground.guards_hold_loop.body scope.input.terms scope.input.instructions scope.input.guards
        scope.input.bodies scope.input.root scope.input.term_order scope.input.term_ground
        scope.automaton window.end i unresolved = .ok tick at ran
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
    {key : Nat → GTerm} {S : Sorts} (sourceAt : ScopeAt tape scope spell key S)
    {position : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) {seed : ground.Seed}
    (checked : ground.seed scope position = .ok seed) (supported : seed ≠ .Unsupported) :
    ∃ span left right window out, expr = .Span span ∧ SourceCertificate.SpanAt tape span left right window ∧
      ground.guards_hold scope window = .ok (some out) ∧
      (if out then seed = .Pair left right ∧ scope.input.term_ground.val[left.val]? = some true ∧
        scope.input.term_ground.val[right.val]? = some true else seed = .Empty) := by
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
        simp only [ite_true] at more
        cases lhs : scope.input.term_ground.val[left.val]? with
        | none => simp [lhs] at more; exact (supported more.symm).elim
        | some first =>
          cases rhs : scope.input.term_ground.val[right.val]? with
          | none => simp [lhs, rhs] at more; exact (supported more.symm).elim
          | some last =>
            cases first <;> cases last <;> simp_all
  | _ => simp_all

/-- Every accepted pair seed uses ground source handles at both endpoints. -/
theorem pair_flags {scope : ground.Scope} {position a b : Usize}
    (checked : ground.seed scope position = .ok (.Pair a b)) :
    scope.input.term_ground.val[a.val]? = some true ∧
    scope.input.term_ground.val[b.val]? = some true := by
  simp only [ground.seed, read_vec, bind_ok] at checked
  cases found : scope.input.instructions.val[position.val]? with
  | none => simp [found] at checked
  | some instruction =>
    cases instruction with
    | Span left right window =>
      simp only [found] at checked
      obtain ⟨answer, _, more⟩ := returnedBind checked
      cases answer with
      | none => simp at more
      | some verdict =>
        cases verdict with
        | false => simp at more
        | true =>
          simp only [ite_true] at more
          cases lhs : scope.input.term_ground.val[left.val]? with
          | none => simp [lhs] at more
          | some first =>
            cases rhs : scope.input.term_ground.val[right.val]? with
            | none => simp [lhs, rhs] at more
            | some last =>
              cases first <;> cases last <;> simp_all
    | _ => simp [found] at checked

theorem empty_meaning {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {key : Nat → GTerm} {S : Sorts} (sourceAt : ScopeAt tape scope spell key S)
    {position : Usize} {expr : RawExpr}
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
    {key : Nat → GTerm} {S : Sorts} (sourceAt : ScopeAt tape scope spell key S)
    {position a b : Usize} {expr : RawExpr}
    (typed : ExprAt tape position expr) (checked : ground.seed scope position = .ok (.Pair a b))
    (rho : Name → PRel) :
    denoteAt S.interp rho (sourceRel expr) = {(key a.val, key b.val)} := by
  obtain ⟨span, left, right, window, out, rfl, shape, verdict, exactSeed⟩ :=
    seed_receipt sourceAt typed checked (by intro impossible; cases impossible)
  cases out with
  | false => simp at exactSeed
  | true =>
    obtain ⟨same, leftRead, rightRead⟩ := exactSeed
    obtain ⟨rfl, rfl⟩ := ground.Seed.Pair.inj same
    have leftAt := ground_pattern sourceAt.spells shape.lhs (sourceAt.terms.symm ▸ (sourceAt.keys _).mp leftRead)
    have rightAt := ground_pattern sourceAt.spells shape.rhs (sourceAt.terms.symm ▸ (sourceAt.keys _).mp rightRead)
    ext ⟨u, v⟩
    simp only [sourceRel, denoteAt, sourceSpan, Span.denAt, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq, leftAt, rightAt]
    refine ⟨fun ⟨_, lhsEq, rhsEq, _⟩ => ⟨lhsEq, rhsEq⟩, ?_⟩
    intro same
    let σ : Nat → GTerm := fun _ => .sym ""
    exact ⟨σ, same.1, same.2, (guards_correct sourceAt shape verdict σ).mp rfl⟩

end RwLogVerified.GroundCertificate
