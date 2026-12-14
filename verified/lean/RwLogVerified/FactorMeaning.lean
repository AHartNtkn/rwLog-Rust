import RwlogDriver.Funs
import RwLogVerified.GroundCertificate
import RwLogVerified.DirectReference.PublicContract
import RwLogVerified.RelationalSource

/-! Denotation of the immutable family cells and a suspended restriction. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std RwLog rwlog_driver family
open SourceCertificate (TermRecord)
open SourceIndex (GroundAt)

abbrev Layer := Usize × Usize

def Words (spell : Nat → Sym) : List Layer → PRel
  | [] => {p | p.1 = p.2}
  | (a,b) :: rest => {p | ∃ tail, (p.1, tail) ∈ Words spell rest ∧
      (p.2 = .app (.sym (spell a.val)) tail ∨ p.2 = .app (.sym (spell b.val)) tail)}

def orient (flip : Bool) (R : PRel) : PRel := if flip then R.inv else R

inductive Shape (cells : List Cell) : Cell → List Layer → Bool → Prop where
  | single {a b flip} : Shape cells (.Product a b none flip) [(a,b)] flip
  | cons {a b flip id child layers}
      (atChild : cells[id.val]? = some child) (tail : Shape cells child layers false) :
      Shape cells (.Product a b (some id) flip) ((a,b) :: layers) flip

structure Context where
  terms : Slice TermRecord
  spell : Nat → Sym
  distinct : Function.Injective spell
  unique : terms.val.Nodup

def Ground (ctx : Context) (id : Usize) (t : GTerm) :=
  GroundAt ctx.terms.val ctx.spell id.val t

inductive Exact (ctx : Context) (cells : List Cell) : Cell → PRel → Prop where
  | unknown {R} : Exact ctx cells .Open R
  | empty : Exact ctx cells .Empty ∅
  | point {l r x y} (left : Ground ctx x l) (right : Ground ctx y r) :
      Exact ctx cells (.Point x y) {(l,r)}
  | identity : Exact ctx cells .Identity {p | p.1 = p.2}
  | product {cell layers flip} (shape : Shape cells cell layers flip) :
      Exact ctx cells cell (orient flip (Words ctx.spell layers))

inductive Pending (ctx : Context) (cells : List Cell) (probe : Probe) : PRel → Prop where
  | checking {l r x y layers flip}
      (first : Ground ctx probe.point.1 l) (second : Ground ctx probe.point.2 r)
      (base : Ground ctx probe.base x) (current : Ground ctx probe.current y)
      (shape : Shape cells probe.layer layers flip) :
      Pending ctx cells probe {p | p = (l,r) ∧ (x,y) ∈ Words ctx.spell layers}

def ResultAt (ctx : Context) (cells : List Cell) (d : Decision) (R : PRel) : Prop :=
  match d with
  | .Done c => Exact ctx cells c R
  | .More p => Pending ctx cells p R

end RwLogVerified.Factor

namespace RwLogVerified.Factor

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr ExprAt SourceAt sourceRel)
open DirectReference (sourceProgram)

structure InputAt (ctx : Context) (raw : RawProgram) (query : RawExpr)
    (tape : source.SourceTape) (input : machine.Input) : Prop where
  accepted : SourceAt raw query tape
  typed : DirectReference.LeafInputAt ctx.spell tape input
  bodies : input.bodies.val = tape.bodies.val
  root : input.root = tape.root
  same : ctx.terms = tape.terms
  layout : SourceIndex.GroundLayout ctx.terms.val input.term_ground.val tape.symbols.val.length

def CellsAt (ctx : Context) (raw : RawProgram) (tape : source.SourceTape) (cells : List Cell) :=
  ∀ {i e c}, ExprAt tape i e → cells[i.val]? = some c →
    Exact ctx cells c ((sourceProgram raw).pairs (sourceRel e))

structure TableAt (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (table : family.Table) : Prop where
  cells : CellsAt ctx raw tape table.cells.val
  pending : ∀ {p e}, table.pending = some p → ExprAt tape table.cells.len e →
    Pending ctx table.cells.val p ((sourceProgram raw).pairs (sourceRel e))

end RwLogVerified.Factor

/-! Meaning of a family read from the checked program's root. -/

namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram)

/-- Missing entries yield an open cell, even while a point restriction
is suspended. A stored entry denotes the query at the admitted root. -/
theorem root_exact {ctx : Context} {raw : RawProgram} {query : RawExpr}
    {tape : source.SourceTape} {input : machine.Input} {table : family.Table} {cell : Cell}
    (valid : InputAt ctx raw query tape input) (known : TableAt ctx raw tape table)
    (read : table.cell input.root = .ok cell) :
    Exact ctx table.cells.val cell ((sourceProgram raw).pairs (sourceRel query)) := by
  simp only [family.Table.cell, family.read, StorageRead.read_vec, valid.root, bind_ok] at read
  cases stored : table.cells.val[tape.root.val]? with
  | none =>
    rw [stored] at read
    cases Result.ok_injective read
    exact .unknown
  | some value =>
    rw [stored] at read
    cases Result.ok_injective read
    exact known.cells valid.accepted.queryAt stored

/-- Each layer refers to a unique child in the same immutable table. -/
theorem Shape.unique {cells : List Cell} {c : Cell} {layers other : List Layer}
    {flip backward : Bool} (a : Shape cells c layers flip) (b : Shape cells c other backward) :
    layers = other ∧ flip = backward := by
  induction a generalizing other backward with
  | single => cases b; exact ⟨rfl, rfl⟩
  | cons atChild _ ih =>
    cases b with
    | cons read tail =>
      obtain rfl := Option.some.inj (atChild.symm.trans read)
      rw [(ih tail).1]
      exact ⟨rfl, rfl⟩

/-- A closed family determines a single ground relation. The open marker
is deliberately excluded because it carries no semantic information. -/
theorem Exact.unique {ctx : Context} {cells : List Cell} {c : Cell} {R S : PRel}
    (a : Exact ctx cells c R) (b : Exact ctx cells c S) (closed : c ≠ .Open) : R = S := by
  cases a with
  | unknown => exact (closed rfl).elim
  | empty | identity =>
    cases b with
    | product shape => cases shape
    | _ => rfl
  | point left right =>
    cases b with
    | point first second =>
      rw [SourceIndex.GroundAt.functional left first, SourceIndex.GroundAt.functional right second]
    | product shape => cases shape
  | product shape =>
    cases b with
    | product other =>
      obtain ⟨rfl, rfl⟩ := shape.unique other
      rfl
    | _ => cases shape

end RwLogVerified.Factor

/-! The factor evaluator reads the same indexed source as the admitted protected query. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std RwLog rwlog_certificate
open SourceCertificate (RawProgram RawExpr)

theorem start_input {Reader : Type} {view : source.NameBytes Reader} {reader : Reader}
    {Names : Type} {index : rwlog_graph.source_structure.DefinitionNames Names} {before after : Names}
    {raw : RawProgram} {query : RawExpr} {input : machine.Input} {claims : gate.SourceClaims}
    {admitted : gate.AdmittedSource} {structureAt : gate.CheckedStructure}
    {pending : gate.PendingStartup} {work left : Usize}
    {witness : Option (rwlog_certificate.rwlog_sorts.sort_wellformed.OwnedCertificate ×
      rwlog_certificate.rwlog_sorts.sort_wellformed.Limits)} {spell : Nat → Sym}
    (bytesAt : SourceCertificate.NameBytesAt view reader)
    (structureRun : gate.check_structure index raw query before = .ok (.Ok structureAt, after))
    (pendingRun : gate.Query.start_with_names view reader structureAt input claims work =
      .ok (.Ok (some pending), left))
    (finished : pending.finish witness = .ok (.Ok admitted))
    (checked : DirectReference.CheckedGate raw query (Gate.inputTape input claims) spell admitted.protected) :
    ∃ ctx : Context, ctx.spell = spell ∧
      InputAt ctx raw query (Gate.inputTape input claims) admitted.protected.reference.input := by
  obtain ⟨_, sourceRun⟩ := Gate.startup_checked_well_formed bytesAt structureRun pendingRun finished
  obtain ⟨_, _, _, same, _, _, ordered, grounded⟩ := Gate.start_source bytesAt sourceRun
  have unique := (SourceIndex.check_order_exact ordered).2.1
  refine ⟨⟨input.terms.deref, spell, checked.distinct, unique⟩, rfl, checked.accepted,
    checked.input, checked.bodies, checked.root, rfl, ?_⟩
  rw [same]
  simpa only [Gate.inputTape, Runtime.Term.deref_list, Slice.len_val, Slice.length] using SourceIndex.check_ground_exact grounded

end RwLogVerified.Factor
