import RwLogVerified.DemandSelectModel
import RwLogVerified.DemandLeaf

/-! An infinite recursive producer and two finite point demands (ACASE10 and ACASE12). -/
namespace RwLogVerified.DemandExample

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver
open SourceCertificate (RawProgram RawExpr RawTerm TermRecord sourceRel)
open DirectReference (sourceProgram)
open Factor (Context InputAt)
open Closure

def producer : RawExpr := .Call "p"

def seed : RawExpr := .Span ⟨.Sym "z", .Sym "z", alloc.vec.Vec.new _⟩

def wrap : RawExpr :=
  .Span ⟨.Var 0#usize, .App (.Sym "s") (.Var 0#usize), alloc.vec.Vec.new _⟩

def program : RawProgram :=
  ⟨alloc.vec.Vec.from [("p", .Or seed (.Seq producer wrap))] (by scalar_tac), alloc.vec.Vec.new _⟩

def pattern (sat : Bool) : Nat → RawTerm
  | 0 => .App (.Sym (if sat then "s" else "t")) (.Sym "z")
  | n+1 => .App (.Sym "s") (pattern sat n)

def point (sat : Bool) (n : Nat) : RawExpr :=
  .Span ⟨.Sym "z", pattern sat n, alloc.vec.Vec.new _⟩

def query (sat : Bool) (n : Nat) : RawExpr := .And producer (point sat n)

def z : GTerm := .sym "z"
def tower : Nat → GTerm
  | 0 => z
  | n + 1 => .app (.sym "s") (tower n)

theorem tower_injective : Function.Injective tower := by
  intro n m
  induction n generalizing m with
  | zero => cases m <;> simp [tower, z]
  | succ n ih =>
    cases m with
    | zero => simp [tower, z]
    | succ m => exact fun eq => congrArg Nat.succ (ih (Term.app.inj eq).2)

theorem generated (n : Nat) :
    (z, tower n) ∈ (sourceProgram program).pairs (sourceRel producer) := by
  let P := sourceProgram program
  change (z, tower n) ∈ P.meaningAt P.sorts.interp "p"
  induction n with
  | zero =>
    rw [ProgramOf.meaningAt_eq]
    exact .inl ⟨fun _ => z, rfl, rfl, fun _ missing => by cases missing⟩
  | succ n ih =>
    rw [ProgramOf.meaningAt_eq]
    exact .inr ⟨tower n, ih, fun _ => tower n, rfl, rfl, fun _ missing => by cases missing⟩

theorem producer_exact :
    (sourceProgram program).pairs (sourceRel producer) = Set.range (fun n => (z, tower n)) := by
  let P := sourceProgram program
  let R := Set.range (fun n => (z, tower n))
  have pre : P.stepAt P.sorts.interp (fun _ => R) ≤ fun _ => R := by
    intro key
    by_cases known : key = "p"
    · subst key
      change (denoteAt P.sorts.interp (fun _ => R) (sourceRel seed) ∪
        PRel.comp R (denoteAt P.sorts.interp (fun _ => R) (sourceRel wrap))) ⊆ R
      rintro ⟨u,v⟩ (⟨σ, hu, hv, _⟩ | ⟨mid, ⟨n, eq⟩, σ, hm, hv, _⟩)
      · exact ⟨0, Prod.ext hu.symm hv.symm⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        change tower n = σ 0 at hm
        change v = .app (.sym "s") (σ 0) at hv
        rw [← hm] at hv
        exact ⟨n+1, Prod.ext rfl hv.symm⟩
    · have none : P.body key = .zero := by
        simp [P, sourceProgram, program, ProgramOf.body, List.lookup,
          show (key == "p") = false by simp [known]]
      change denoteAt _ _ (P.body key) ⊆ R
      rw [none]
      exact Set.empty_subset _
  exact Set.Subset.antisymm (OrderHom.lfp_le _ pre "p") (Set.range_subset_iff.mpr generated)

theorem producer_infinite : ((sourceProgram program).pairs (sourceRel producer)).Infinite := by
  rw [producer_exact]
  exact Set.infinite_range_of_injective (fun _ _ eq => tower_injective (Prod.mk.inj eq).2)

def output (sat : Bool) : Nat → GTerm
  | 0 => .app (.sym (if sat then "s" else "t")) z
  | n+1 => .app (.sym "s") (output sat n)

private theorem instantiate (sat : Bool) (n : Nat) (σ : Nat → GTerm) :
    (SourceCertificate.rawPattern (pattern sat n)).bind σ = output sat n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (RwLog.Term.app (.sym "s")) ih

private theorem conflict (n k : Nat) : tower k ≠ output false n := by
  induction n generalizing k with
  | zero => cases k <;> simp [tower, z, output]
  | succ n ih =>
    cases k with
    | zero => simp [tower, z, output]
    | succ k => exact fun eq => ih k (RwLog.Term.app.inj eq).2

theorem restricted_exact (sat : Bool) (n : Nat) :
    (sourceProgram program).pairs (sourceRel (query sat n)) = if sat then {(z, tower (n+1))} else ∅ := by
  have pointAt : (sourceProgram program).pairs (sourceRel (point sat n)) =
      {(z, output sat n)} := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨σ, a, b, _⟩
      exact Set.mem_singleton_iff.mpr (Prod.ext a (b.trans (instantiate sat n σ)))
    · intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp eq)
      exact ⟨fun _ => z, rfl, (instantiate sat n _).symm, fun _ missing => by cases missing⟩
  change (sourceProgram program).pairs (sourceRel producer) ∩
    (sourceProgram program).pairs (sourceRel (point sat n)) = _
  rw [pointAt]
  cases sat with
  | true =>
    have h : output true n = tower (n+1) := by
      clear pointAt
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (RwLog.Term.app (.sym "s")) ih
    rw [h]
    exact Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (generated _))
  | false =>
    rw [producer_exact]
    apply Set.eq_empty_of_forall_notMem
    rintro pair ⟨⟨k, rfl⟩, member⟩
    exact conflict n k (Prod.mk.inj (Set.mem_singleton_iff.mp member)).2

private theorem no_sorts : (sourceProgram program).sorts.WellFormed := by
  intro ns
  cases ns with
  | nil =>
    right; right
    apply (Set.infinite_range_of_injective tower_injective).mono
    simp
  | cons n ns =>
    left
    apply Set.eq_empty_of_forall_notMem
    intro t mem
    have missing : (sourceProgram program).sorts.lookup n = none := rfl
    cases mem n (List.mem_cons_self ..) with
    | case here _ _ _ | rest here _ _ _ _ _ => rw [missing] at here; contradiction

theorem producer_valid : (sourceProgram program).WellFormed (sourceRel producer) := by
  refine ⟨by decide, ?_, no_sorts, ?_⟩
  · intro n mem
    change n ∈ ["p","p"] at mem
    change n ∈ ["p"]
    simpa using mem
  · intro s mem
    change s ∈ [_, _] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl

theorem pinned_generated (n : Nat) :
    (z, tower n) ∈ Optimized.EpochTrace.runtime.allEmittedPairs (sourceProgram program) (sourceRel producer) := by
  rw [Optimized.EpochTrace.allEmittedPairs_eq_pairs producer_valid]
  exact generated n

theorem query_valid (sat : Bool) (n : Nat) : (sourceProgram program).WellFormed (sourceRel (query sat n)) := by
  refine ⟨producer_valid.1, producer_valid.2.1, no_sorts, ?_⟩
  intro s mem
  change s ∈ [_, _, _] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> try rfl
  have valid : (SourceCertificate.rawPattern (pattern sat n)).firstOrder = true := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pattern, SourceCertificate.rawPattern, Term.firstOrder, ih]
  simp [SourceCertificate.sourceSpan, Span.firstOrder, valid, SourceCertificate.rawPattern,
    Term.firstOrder, alloc.vec.Vec.new]

theorem pinned_restricted (sat : Bool) (n : Nat) :
    Optimized.EpochTrace.runtime.allEmittedPairs (sourceProgram program) (sourceRel (query sat n)) =
      if sat then {(z, tower (n+1))} else ∅ := by
  rw [Optimized.EpochTrace.allEmittedPairs_eq_pairs (query_valid sat n), restricted_exact]

/-- The loader emits the definition before the query. Both use the shared
handle for z. The failing restriction needs one extra symbol record for t. -/
def initialTerms : List TermRecord :=
  [(1#u8, 1#usize, 0#usize), (0#u8, 0#usize, 0#usize), (1#u8, 2#usize, 0#usize),
    (2#u8, 2#usize, 1#usize)]

def instructions (target : Usize) : List source.Instruction :=
  [.Span 0#usize 0#usize ⟨0#usize,0#usize⟩, .Call 0#usize,
   .Span 1#usize 3#usize ⟨0#usize,0#usize⟩, .Seq 1#usize 2#usize, .Or 0#usize 3#usize,
   .Call 0#usize, .Span 0#usize target ⟨0#usize,0#usize⟩, .And 5#usize 6#usize]

structure Layout (input : machine.Input) (target : Usize) : Prop where
  code : input.instructions.val = instructions target
  arena : ∃ tail, input.terms.val = initialTerms ++ tail
  bodies : input.bodies.val = [4#usize]
  root : input.root = 7#usize

variable {ctx : Context} {tape : source.SourceTape} {input : machine.Input} {sat : Bool}
  {n : Nat} {target : Usize}

private theorem grounded {i : Usize}
    (checked : SourceCertificate.TermAt tape.symbols tape.terms i (pattern sat n)) :
    ∃ t, SourceIndex.GroundAt tape.terms.val ctx.spell i.val t := by
  induction n generalizing i with
  | zero =>
    cases checked with
    | app read l r left right =>
      cases left with | sym a _ =>
        cases right with | sym b _ =>
          exact ⟨_, .app read l r (.sym a) (.sym b)⟩
  | succ n ih =>
    cases checked with
    | app read l r left right =>
      obtain ⟨_, arg⟩ := ih right
      cases left with | sym a _ => exact ⟨_, .app read l r (.sym a) arg⟩

private theorem validated (valid : InputAt ctx program (query sat n) tape input)
    (shape : Layout input target) :
    input.term_ground.val[0]? = some true ∧ input.term_ground.val[1]? = some false ∧
      input.term_ground.val[target.val]? = some true := by
  have layout := valid.layout
  obtain ⟨_, arena⟩ := shape.arena
  rw [valid.same, ← valid.typed.terms, Runtime.Term.deref_list, arena] at layout
  refine ⟨?_, ?_, ?_⟩
  · cases layout.records 0 (1#u8, 1#usize, 0#usize) rfl with
    | sym _ _ flag => exact flag
  · cases layout.records 1 (0#u8, 0#usize, 0#usize) rfl with
    | var _ flag => exact flag
  · apply (SourceIndex.ground_iff valid.layout ctx.spell _).mpr
    rw [valid.same]
    have typed := valid.accepted.queryAt
    rw [← valid.root, shape.root] at typed
    cases typed with
    | and read _ _ _ bound =>
      rw [← valid.typed.instructions, shape.code] at read
      change some (.And 5#usize 6#usize : source.Instruction) = _ at read
      cases read
      cases bound with
      | span record spanAt =>
        rw [← valid.typed.instructions, shape.code] at record
        change some (.Span 0#usize target ⟨0#usize,0#usize⟩ : source.Instruction) = _ at record
        cases record
        exact grounded (ctx := ctx) (tape := tape) (sat := sat) (n := n) spanAt.rhs

private theorem wrap_supported (shape : Layout input target)
    (flag : input.term_ground.val[1]? = some false) :
    Supported input (1#u8, 1#usize, 3#usize, 0#usize, 0#usize) := by
  refine fun _ => ⟨rfl, .Product 2#usize 2#usize none false, ?_, by simp⟩
  obtain ⟨_, arena⟩ := shape.arena
  simp [family.leaf, StorageRead.read_vec, arena, flag, initialTerms]
  rfl

theorem selected (valid : InputAt ctx program (query sat n) tape input)
    (shape : Layout input target) (room : 32 * period input ≤ Usize.max) : Selected input := by
  obtain ⟨base, varFlag, requested⟩ := validated valid shape
  have size : nodes input = 8 := by rw [nodes, shape.code]; rfl
  have seedAt : recordAt input 0#usize = some (1#u8, 0#usize, 0#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code]; rfl
  have recur : recordAt input 1#usize = some (6#u8, 4#usize, 0#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code, shape.bodies]; rfl
  have stepAt : recordAt input 2#usize = some (1#u8, 1#usize, 3#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code]; rfl
  have seqAt : recordAt input 3#usize = some (4#u8, 1#usize, 2#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code]; rfl
  have body : recordAt input 4#usize = some (2#u8, 0#usize, 3#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code]; rfl
  have call : recordAt input 5#usize = some (6#u8, 4#usize, 0#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code, shape.bodies]; rfl
  have bound : recordAt input 6#usize = some (1#u8, 0#usize, target, 0#usize, 0#usize) := by
    rw [recordAt, shape.code]; rfl
  have root : recordAt input 7#usize = some (3#u8, 5#usize, 6#usize, 0#usize, 0#usize) := by
    rw [recordAt, shape.code]; rfl
  have ground {x y : Usize} (left : input.term_ground.val[x.val]? = some true)
      (right : input.term_ground.val[y.val]? = some true) :
      Supported input (1#u8, x, y, 0#usize, 0#usize) := by
    refine fun _ => ⟨rfl, .Point x y, Demand.leaf_point _ ?_ ?_, by simp⟩
    · rwa [Runtime.Term.deref_list]
    · rwa [Runtime.Term.deref_list]
  have records (i : Usize) (inside : i.val < nodes input) :
      ∃ r, recordAt input i = some r ∧ Supported input r ∧ RightLeaf input r := by
    rw [size] at inside
    have positions : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize ∨ i = 3#usize ∨
        i = 4#usize ∨ i = 5#usize ∨ i = 6#usize ∨ i = 7#usize := by scalar_tac
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, seedAt, ground base base, by simp [RightLeaf]⟩
    · exact ⟨_, recur, by simp [Supported], by simp [RightLeaf]⟩
    · exact ⟨_, stepAt, wrap_supported shape varFlag, by simp [RightLeaf]⟩
    · exact ⟨_, seqAt, by simp [Supported], fun _ => ⟨_, stepAt, rfl⟩⟩
    · exact ⟨_, body, by simp [Supported], by simp [RightLeaf]⟩
    · exact ⟨_, call, by simp [Supported], by simp [RightLeaf]⟩
    · exact ⟨_, bound, ground base requested, by simp [RightLeaf]⟩
    · exact ⟨_, root, by simp [Supported], by simp [RightLeaf]⟩
  refine ⟨?_, ?_, ⟨1#usize, _, by rw [size]; decide, recur, rfl, by decide⟩, .inr ⟨?_, ?_⟩⟩
  · exact ⟨by rw [size]; decide, room⟩
  · intro i inside
    obtain ⟨r, read, ok, _⟩ := records i inside
    exact ⟨r, read, ok⟩
  · intro i inside
    obtain ⟨r, read, _, leafAt⟩ := records i inside
    exact ⟨r, read, leafAt⟩
  · have pointBound : Bounded input 6#usize := by
      rw [Bounded]
      refine ⟨by rw [size]; decide, _, bound, ?_⟩
      exact fun _ => ⟨rfl, base, requested⟩
    rw [shape.root, Bounded]
    exact ⟨by rw [size]; decide, _, root, .inr ⟨by decide, pointBound⟩⟩

end RwLogVerified.DemandExample
