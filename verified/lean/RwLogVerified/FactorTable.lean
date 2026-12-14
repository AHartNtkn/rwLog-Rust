import RwLogVerified.FactorMeaning
import RwLogVerified.FactorAlgebra

/-! Exact denotations of unguarded source spans recognized by the extracted leaf operation. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_driver family
open rwlog_certificate
open SourceCertificate (RawSpan RawTerm TermRecord TermAt SpanAt rawPattern sourceSpan)
open StorageRead (read_slice)

private def unmarked : Slice Bool := Slice.from [] (by simp)

private theorem skip_point {terms : Slice TermRecord} {flags : Slice Bool} {x y : Usize}
    (skip : ¬ (flags.val[x.val]? = some true ∧ flags.val[y.val]? = some true)) :
    family.leaf terms flags x y = family.leaf terms unmarked x y := by
  simp only [family.leaf, read_slice, bind_ok, unmarked, Slice.from_val, List.getElem?_nil]
  rcases hx : flags.val[x.val]? with _ | (_ | _)
  · rfl
  · rfl
  · rcases hy : flags.val[y.val]? with _ | (_ | _)
    · rfl
    · rfl
    · exact (skip ⟨hx, hy⟩).elim

private theorem symbolic_leaf {symbols : Slice String} {terms : Slice TermRecord}
    {spell : Nat → Sym} {x y : Usize} {l r : RawTerm} {c : Cell}
    (spelled : ∀ (id : Usize) label, symbols.val[id.val]? = some label → spell id.val = label)
    (left : TermAt symbols terms x l) (right : TermAt symbols terms y r)
    (ran : family.leaf terms unmarked x y = .ok c) :
    c = .Open ∨ (∃ slot, c = .Identity ∧ l = .Var slot ∧ r = .Var slot) ∨
      ∃ id : Usize, ∃ slot, c = .Product id id none false ∧ l = .Var slot ∧
        r = .App (.Sym (spell id.val)) (.Var slot) := by
  simp only [family.leaf, read_slice, bind_ok, unmarked, Slice.from_val, List.getElem?_nil] at ran
  cases left with
  | sym record _ | app record _ _ _ _ =>
    simp [record] at ran
    exact .inl (Result.ok_injective ran.symm)
  | @var _ slot record =>
    by_cases equal : x = y
    · subst y
      simp [record] at ran
      exact .inr (.inl ⟨slot, (Result.ok_injective ran.symm), rfl, DirectReference.source_unique right (.var record)⟩)
    simp only [record, equal] at ran
    cases right with
    | var stored | sym stored _ =>
      simp [stored] at ran
      exact .inl (Result.ok_injective ran.symm)
    | @app _ f arg fn body stored _ _ node tail =>
      by_cases argEq : arg = x
      · subst arg
        have same := DirectReference.source_unique tail (.var record)
        cases node with
        | var entry | app entry _ _ _ _ =>
          simp [stored, entry] at ran
          exact .inl (Result.ok_injective ran.symm)
        | @sym _ id label entry named =>
          simp [stored, entry] at ran
          exact .inr (.inr ⟨id, slot, (Result.ok_injective ran.symm), rfl, by rw [spelled _ _ named, same]⟩)
      · simp [stored, argEq] at ran
        exact .inl (Result.ok_injective ran.symm)

theorem leaf_exact {ctx : Context} {cells : List Cell} {tape : source.SourceTape}
    {flags : Slice Bool} {x y : Usize} {raw : RawSpan} {guards : source.Window} {c : Cell}
    (typed : SpanAt tape raw x y guards) (noGuards : guards.first = guards.end)
    (same : ctx.terms = tape.terms)
    (layout : SourceIndex.GroundLayout ctx.terms.val flags.val tape.symbols.val.length)
    (spelled : ∀ (id : Usize) label, tape.symbols.val[id.val]? = some label → ctx.spell id.val = label)
    (ran : family.leaf ctx.terms flags x y = .ok c) (M : Interp) :
    Exact ctx cells c ((sourceSpan raw).denAt M) := by
  have empty : raw.c.val = [] := by
    have len := typed.window.2.2
    rw [noGuards, Nat.sub_self] at len
    exact List.length_eq_zero_iff.mp len.symm
  have left : TermAt tape.symbols ctx.terms x raw.l := same.symm ▸ typed.lhs
  have right : TermAt tape.symbols ctx.terms y raw.r := same.symm ▸ typed.rhs
  by_cases both : flags.val[x.val]? = some true ∧ flags.val[y.val]? = some true
  · simp [family.leaf, read_slice, both.1, both.2] at ran
    subst c
    obtain ⟨l, gl⟩ := (SourceIndex.ground_iff layout ctx.spell _).mp both.1
    obtain ⟨r, gr⟩ := (SourceIndex.ground_iff layout ctx.spell _).mp both.2
    have den : (sourceSpan raw).denAt M = {(l,r)} := by
      ext ⟨a,b⟩
      have : Nonempty GTerm := ⟨l⟩
      simp [sourceSpan, Span.denAt, empty, GroundCertificate.ground_pattern spelled left gl,
        GroundCertificate.ground_pattern spelled right gr]
    rw [den]
    exact .point gl gr
  rw [skip_point both] at ran
  rcases symbolic_leaf spelled left right ran with rfl | ⟨slot, rfl, lhs, rhs⟩ |
      ⟨id, slot, rfl, lhs, rhs⟩
  · exact .unknown
  · have den : (sourceSpan raw).denAt M = {p | p.1 = p.2} := by
      ext ⟨a,b⟩
      simp [sourceSpan, Span.denAt, empty, lhs, rhs, rawPattern]
      exact ⟨fun ⟨_, h, k⟩ => h.trans k.symm, fun eq => ⟨fun _ => b, eq, rfl⟩⟩
    rw [den]
    exact .identity
  · have den : (sourceSpan raw).denAt M = orient false (Words ctx.spell [(id,id)]) := by
      ext ⟨a,b⟩
      simp [sourceSpan, Span.denAt, empty, lhs, rhs, rawPattern, Term.bind, orient, Words]
      exact ⟨fun ⟨_, h, k⟩ => by rw [h, k], fun eq => ⟨fun _ => a, rfl, eq⟩⟩
    rw [den]
    exact .product .single

end RwLogVerified.Factor

/-! Semantic preservation for one extracted family instruction. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr ExprAt sourceRel)
open DirectReference (sourceProgram source_call_body)

private theorem cell_result {op : Result Cell} {out : Decision}
    (ran : (do let c ← op; ok (Decision.Done c)) = .ok out) :
    ∃ c, op = .ok c ∧ out = .Done c := by
  obtain ⟨c, ran, r⟩ := SourceCertificate.returnedBind ran
  exact ⟨c, ran, Result.ok_injective r.symm⟩

/-- Operands below the cursor are present. A call can also point forward, in
which case the extracted read returns an open cell. -/
theorem lower_exact {ctx : Context} {raw : RawProgram} {query e : RawExpr}
    {tape : source.SourceTape} {input : machine.Input} {cells : Slice Cell} {pos : Usize}
    {record : RelationalSource.Record} {out : Decision}
    (valid : InputAt ctx raw query tape input)
    (known : CellsAt ctx raw tape cells.val) (len : pos.val = cells.val.length)
    (typed : ExprAt tape pos e)
    (read : input.instructions.val[pos.val]?.bind (RelationalSource.encode input.bodies.val) = some record)
    (ran : family.lower cells input.terms.deref input.term_ground.deref record = .ok out) :
    ResultAt ctx cells.val out ((sourceProgram raw).pairs (sourceRel e)) := by
  have earlier {i : Usize} {child : RawExpr} (before : i < pos) (atChild : ExprAt tape i child) :
      ∃ c, family.read cells i = .ok c ∧ cells.val[i.val]? = some c ∧
        Exact ctx cells.val c ((sourceProgram raw).pairs (sourceRel child)) := by
    have lt : i.val < cells.val.length := len ▸ (UScalar.lt_equiv _ _).mp before
    have stored := List.getElem?_eq_getElem lt
    exact ⟨_, by simp [family.read, StorageRead.read_slice, stored], stored, known atChild stored⟩
  rw [valid.typed.instructions] at read
  cases typed with
  | zero inst =>
    simp [inst, RelationalSource.encode] at read
    subst record
    cases Result.ok_injective ran
    exact Exact.empty
  | @span _ _ l r guards inst span =>
    simp [inst, RelationalSource.encode] at read
    subst record
    by_cases empty : guards.first = guards.end
    · simp [family.lower, empty, valid.typed.terms, ← valid.same] at ran
      obtain ⟨c, leaf, rfl⟩ := cell_result ran
      exact leaf_exact (flags := input.term_ground.deref) span empty valid.same
        (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using valid.layout)
        valid.typed.spells leaf (sourceProgram raw).sorts.interp
    · simp [family.lower, empty] at ran
      cases Result.ok_injective ran
      exact Exact.unknown
  | or inst lt rt left right =>
    simp [inst, RelationalSource.encode] at read
    subst record
    obtain ⟨a, ra, _, ea⟩ := earlier lt left
    obtain ⟨b, rb, _, eb⟩ := earlier rt right
    simp [family.lower, ra, rb] at ran
    obtain ⟨c, union, rfl⟩ := cell_result ran
    exact union_exact ea eb union
  | and inst lt rt left right =>
    simp [inst, RelationalSource.encode] at read
    subst record
    obtain ⟨a, ra, _, ea⟩ := earlier lt left
    obtain ⟨b, rb, _, eb⟩ := earlier rt right
    simp [family.lower, ra, rb] at ran
    exact meet_exact ea eb ran
  | seq inst lt rt left right =>
    simp [inst, RelationalSource.encode] at read
    subst record
    obtain ⟨a, ra, stored, ea⟩ := earlier lt left
    obtain ⟨b, rb, _, eb⟩ := earlier rt right
    simp [family.lower, ra, rb] at ran
    obtain ⟨c, compose, rfl⟩ := cell_result ran
    exact compose_exact ea eb stored compose
  | conv inst before child =>
    simp [inst, RelationalSource.encode] at read
    subst record
    obtain ⟨a, ra, _, ea⟩ := earlier before child
    simp [family.lower, ra] at ran
    obtain ⟨c, converse, rfl⟩ := cell_result ran
    exact converse_exact ea converse
  | @call _ _ _ spelling inst named spelled =>
    obtain ⟨entry, body, selected, bodyAt, definition⟩ :=
      source_call_body valid.accepted (.call inst named spelled) inst
    simp [inst, RelationalSource.encode, valid.bodies, selected] at read
    subst record
    have call : (sourceProgram raw).pairs (.call spelling) = (sourceProgram raw).pairs (sourceRel body) := by
      rw [← definition]
      exact ProgramOf.meaningAt_eq _ _ _
    rw [sourceRel, call]
    cases stored : cells.val[entry.val]? with
    | some c =>
      simp [family.lower, family.read, StorageRead.read_slice, stored] at ran
      cases Result.ok_injective ran
      exact known bodyAt stored
    | none =>
      simp [family.lower, family.read, StorageRead.read_slice, stored] at ran
      cases Result.ok_injective ran
      exact Exact.unknown

end RwLogVerified.Factor

/-! Preservation of exact family cells and suspended probes by the extracted table. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr ExprAt sourceRel)
open DirectReference (sourceProgram)
open alloc.vec (Vec)

private theorem Shape.append {cells : List Cell} {c : Cell} {layers : List Layer} {flip : Bool}
    (shape : Shape cells c layers flip) (next : Cell) :
    Shape (cells ++ [next]) c layers flip := by
  induction shape with
  | single => exact .single
  | cons atChild _ ih =>
    refine .cons ?_ ih
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp atChild).choose]

private theorem Exact.append {ctx : Context} {cells : List Cell} {c : Cell} {R : PRel}
    (known : Exact ctx cells c R) (next : Cell) : Exact ctx (cells ++ [next]) c R := by
  cases known with
  | unknown => exact .unknown
  | empty => exact .empty
  | point first second => exact .point first second
  | identity => exact .identity
  | product shape => exact .product (shape.append next)

private theorem cells_append {ctx : Context} {raw : RawProgram} {tape : source.SourceTape}
    {cells : Vec Cell} {next : Cell}
    (known : CellsAt ctx raw tape cells.val)
    (fresh : ∀ {e}, ExprAt tape cells.len e →
      Exact ctx cells.val next ((sourceProgram raw).pairs (sourceRel e))) :
    CellsAt ctx raw tape (cells.val ++ [next]) := by
  intro i e c typed found
  by_cases inside : i.val < cells.val.length
  · rw [List.getElem?_append_left inside] at found
    exact (known typed found).append next
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_append, List.length_singleton] at bound
  have pos : cells.len.val = cells.val.length := Vec.len_val cells
  have last : i = cells.len := UScalar.eq_of_val_eq (by omega)
  subst i
  rw [pos, List.getElem?_append_right le_rfl, Nat.sub_self] at found
  cases Option.some.inj found
  exact (fresh typed).append next

private theorem pushed_cells {before after : Vec Cell} {next : Cell}
    (ran : before.push next = .ok after) : after.val = before.val ++ [next] := by
  simp only [Vec.push] at ran
  split at ran
  · cases Result.ok_injective ran
    simp
  · simp at ran

theorem new_exact {ctx : Context} {raw : RawProgram} {tape : source.SourceTape} {table : family.Table}
    (ran : family.Table.new = .ok table) : TableAt ctx raw tape table := by
  cases Result.ok_injective ran
  constructor
  · intro _ _ _ _ found
    simp [Vec.new] at found
  · intro _ _ found
    cases found

theorem step_exact {S : Type} {reader : family.Source S} {s : S} {ctx : Context}
    {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape} {input : machine.Input}
    {before after : family.Table}
    (valid : InputAt ctx raw query tape input) (known : TableAt ctx raw tape before)
    (record : ∀ pos, reader.record s pos = .ok
      (input.instructions.val[pos.val]?.bind (RelationalSource.encode input.bodies.val)))
    (terms : reader.terms s = .ok input.terms.deref)
    (ground : reader.ground s = .ok input.term_ground.deref)
    (ran : before.step reader s = .ok after) : TableAt ctx raw tape after := by
  unfold family.Table.step at ran
  obtain ⟨d, decision, finished⟩ := SourceCertificate.returnedBind ran
  have correct : ∀ {e}, ExprAt tape before.cells.len e →
      ResultAt ctx before.cells.val d ((sourceProgram raw).pairs (sourceRel e)) := by
    intro e typed
    have readCells : before.cells.deref.val = before.cells.val := by
      simp only [Vec.deref, Slice.from_val]
    rw [← readCells]
    cases suspended : before.pending with
    | some p =>
      simp only [suspended, terms, valid.typed.terms, ← valid.same, bind_ok] at decision
      exact probe_exact (cells := before.cells.deref)
        (by rw [readCells]; exact known.pending suspended typed) decision
    | none =>
      simp only [suspended, record, bind_ok] at decision
      cases stored : input.instructions.val[before.cells.len.val]?.bind
          (RelationalSource.encode input.bodies.val) with
      | none =>
        rw [stored] at decision
        cases Result.ok_injective decision
        exact Exact.unknown
      | some entry =>
        simp only [stored, terms, ground, bind_ok] at decision
        exact lower_exact (cells := before.cells.deref) (pos := before.cells.len) valid
          (by rw [readCells]; exact known.cells) (by rw [readCells]; exact Vec.len_val before.cells)
          typed stored decision
  cases d with
  | More p =>
    cases Result.ok_injective finished
    refine ⟨known.cells, ?_⟩
    intro _ e pending typed
    cases Option.some.inj pending
    exact correct typed
  | Done next =>
    obtain ⟨extended, pushed, saved⟩ := SourceCertificate.returnedBind finished
    cases Result.ok_injective saved
    constructor
    · change CellsAt ctx raw tape extended.val
      rw [pushed_cells pushed]
      exact cells_append (cells := before.cells) known.cells (fun typed => correct typed)
    · intro _ _ pending
      cases pending

end RwLogVerified.Factor
