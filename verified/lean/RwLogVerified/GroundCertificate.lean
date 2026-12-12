import RwLogVerified.RecurrenceCertificate
import RwLogVerified.TableScan
import RwLogVerified.SourceIndex
import RwLogVerified.GuardPrefix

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
  guard_index : GuardPrefix.IndexAt scope
  key_at : ∀ i term, SourceIndex.GroundAt scope.input.terms.val spell i term → key i = term
  member : ∀ {sortId argument : Usize} {label : String} {term : RawTerm} {answer : Bool},
    tape.symbols.val[sortId.val]? = some label → TermAt tape.symbols tape.terms argument term →
    ground.member scope.automaton sortId argument = .ok (some answer) →
    ∀ σ : Nat → GTerm, answer = true ↔ S.Mem label ((rawPattern term).bind σ)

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
  have ordered := typed.window.1
  have width := typed.window.2.2
  have decision {i : Nat} {g : RawTerm} {id : Usize} {verdict : Bool}
      (stored : span.c.val[i]? = some g)
      (read : scope.input.guards.val[window.first.val + i]? = some id)
      (checked : ground.guard scope id = .ok (some verdict)) :
      verdict = true ↔ (rawPattern g).bind σ ∈ S.interp := by
    obtain ⟨handle, found, termAt⟩ := typed.terms i g (Nat.zero_le _) stored
    rw [← sourceAt.guards] at read
    obtain rfl := Option.some.inj (read.symm.trans found)
    exact guard_correct sourceAt termAt checked σ
  rcases GuardPrefix.window_exact sourceAt.guard_index run with ⟨rfl, all⟩ | ⟨rfl, i, id, lo, hi, read, bad⟩
  · simp only [eq_self, true_iff]
    intro guard member
    obtain ⟨g, original, rfl⟩ := List.mem_map.mp member
    obtain ⟨j, stored⟩ := List.mem_iff_getElem?.mp original
    have inside := (List.getElem?_eq_some_iff.mp stored).choose
    obtain ⟨handle, found, passed⟩ := all (window.first.val + j) (by omega) (by omega)
    exact (decision stored found passed).mp rfl
  · simp only [Bool.false_eq_true, false_iff]
    intro all
    let j := i - window.first.val
    have offset : window.first.val + j = i := by omega
    have inside : j < span.c.val.length := by omega
    have stored : span.c.val[j]? = some span.c.val[j] := List.getElem?_eq_getElem inside
    have member : rawPattern span.c.val[j] ∈ (sourceSpan span).c := by
      exact List.mem_map.mpr ⟨_, List.mem_of_getElem? stored, rfl⟩
    rw [← offset] at read
    exact Bool.false_ne_true ((decision stored read bad).mpr (all _ member))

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
