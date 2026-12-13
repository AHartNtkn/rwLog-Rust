import RwLogVerified.FamilyCandidate
import RwLogVerified.RegionArena
import RwLogVerified.OccursFamily

/-! Exact existential projection at the matching-to-readback transition. -/
namespace RwLogVerified.FamilyCandidate

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_relational RwLog
open rwlog_certificate.rwlog_term
open Runtime.Term (DecisionAt Equation EqsSat TermAt Model Satisfies eq_sat_exact)
open RegionArena (atZero)
open FamilyPorts (jointProduct)
open RelationalSource (patternReader)

variable {source : gate.AdmittedSource} {layout : product.Layout} {region : planner.Region}
  {tables : Slice demand.Table} {start : Candidate} {names : Nat → Sym}
  {width : Usize} {eqs : List Equation}

/-- A single ground assignment witnesses the entire interface and all its
constraints. Variables absent from the interface remain existential. -/
def Projects (arena : direct.System) (spell : Nat → Sym) (slots : Usize)
    (ports guards : List Usize) (M : Interp) (row : List GTerm) (σ : Nat → GTerm) : Prop :=
  List.Forall₂ (fun id value => ∃ t, TermAt arena.nodes.deref spell slots.val (atZero id) t ∧
    t.bind σ = value) ports row ∧
  ∀ id ∈ guards, ∃ t, TermAt arena.nodes.deref spell slots.val (atZero id) t ∧ t.bind σ ∈ M

private theorem instances {arena : direct.System} {θ : Nat → Pat}
    (solves : EqsSat arena.nodes.deref names width.val θ eqs)
    (τ : Nat → GTerm) :
    EqsSat arena.nodes.deref names width.val (fun x => (θ x).bind τ) eqs := by
  intro eq mem
  obtain ⟨a, b, left, right, equal⟩ := solves eq mem
  exact ⟨a, b, left, right, by simpa only [Term.bind_bind] using congrArg (Term.bind τ) equal⟩

/-- The exact rows with their residual constraints are preserved for every
interpretation and every interface, including repeated and hidden ports.
The substitution comes from the bank of the actual next Rust candidate. -/
theorem Decides.projection (decision : Decides source layout region tables start names width eqs) :
    ∃ n before after tag,
      Reaches source layout region tables start n before ∧
      (withSystem start before).step patternReader jointProduct source layout region tables =
        .ok (next start after tag) ∧
      after.nodes = start.product.arena.nodes ∧
      ((tag = .NoSolution ∧ ∀ σ : Nat → GTerm,
          ¬ EqsSat start.product.arena.nodes.deref names width.val σ eqs) ∨
       (tag = .Solved ∧ ∃ θ, Model after.nodes.deref names width.val after.solver.state.bindings.val θ ∧
         ∀ M row,
          (∃ σ, EqsSat start.product.arena.nodes.deref names width.val σ eqs ∧
            Projects start.product.arena names width region.interface.val start.product.guards.val M row σ) ↔
          ∃ τ, Projects after names width region.interface.val start.product.guards.val M row
            (fun x => (θ x).bind τ))) := by
  obtain ⟨n, before, after, tag, reached, call, terminal, stable, answer⟩ := decision
  refine ⟨n, before, after, tag, reached, call, stable, ?_⟩
  rcases terminal with rfl | rfl
  · obtain ⟨θ, model, solves, factors⟩ := answer
    refine .inr ⟨rfl, θ, model, ?_⟩
    intro M row
    unfold Projects
    rw [← stable]
    constructor
    · rintro ⟨σ, sat, projected⟩
      exact ⟨σ, by simpa only [factors σ sat] using projected⟩
    · rintro ⟨τ, projected⟩
      exact ⟨_, instances (arena := after) (width := width) solves τ, projected⟩
  · exact .inl ⟨rfl, fun σ => by rw [← stable]; exact answer σ⟩

/-- A contradiction at any shared port kills the candidate before projection,
even with arbitrary further factors, guards and projected columns. -/
theorem Decides.conflict (decision : Decides source layout region tables start names width eqs)
    {port lhs rhs : Usize} {p a b : Pat}
    (shared : TermAt start.product.arena.nodes.deref names width.val (atZero port) p)
    (left : TermAt start.product.arena.nodes.deref names width.val (atZero lhs) a)
    (right : TermAt start.product.arena.nodes.deref names width.val (atZero rhs) b)
    (first : (atZero port, atZero lhs) ∈ eqs) (second : (atZero port, atZero rhs) ∈ eqs)
    (clash : ∀ σ : Nat → GTerm, a.bind σ ≠ b.bind σ) :
    ∃ n before after, Reaches source layout region tables start n before ∧
      (withSystem start before).step patternReader jointProduct source layout region tables =
        .ok (2#u8, withSystem start after) := by
  obtain ⟨n, before, after, tag, reached, call, terminal, stable, answer⟩ := decision
  rcases terminal with rfl | rfl
  · obtain ⟨θ, _, solves, _⟩ := answer
    rw [stable] at solves
    let τ : Nat → GTerm := fun _ => .sym ""
    let σ := fun x => (θ x).bind τ
    have sat := instances (arena := start.product.arena) (width := width) solves τ
    have ha := (eq_sat_exact σ shared left).mp (sat _ first)
    have hb := (eq_sat_exact σ shared right).mp (sat _ second)
    exact (clash σ (ha.symm.trans hb)).elim
  · exact ⟨_, _, _, reached, call⟩

/-- ACASE04 after import. Slot allocation is arbitrary. Either boundary
may be presented first and the other columns need not be ground. -/
theorem Decides.occurs (decision : Decides source layout region tables start names width eqs)
    {port lhs rhs x y : Usize} {p : Pat}
    (shared : TermAt start.product.arena.nodes.deref names width.val (atZero port) p)
    (left : TermAt start.product.arena.nodes.deref names width.val (atZero lhs)
      (SourceCertificate.rawPattern (OccursFamily.repeated x)))
    (right : TermAt start.product.arena.nodes.deref names width.val (atZero rhs)
      (SourceCertificate.rawPattern (OccursFamily.nested y)))
    (first : (atZero port, atZero lhs) ∈ eqs) (second : (atZero port, atZero rhs) ∈ eqs) :
    ∃ n before after, Reaches source layout region tables start n before ∧
      (withSystem start before).step patternReader jointProduct source layout region tables =
        .ok (2#u8, withSystem start after) :=
  decision.conflict shared left right first second (fun σ => OccursFamily.no_ground_match x y σ σ)

end RwLogVerified.FamilyCandidate
