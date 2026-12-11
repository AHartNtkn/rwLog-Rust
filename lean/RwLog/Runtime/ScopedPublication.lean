import RwLog.Runtime.ScopedEngineCorrect

/-!
Semantic provenance for the checked jobs that can add rows to a keyed
producer. The deque simulation supplies the exact prior rows and the
solver/readback simulation supplies each new publication's provenance.
-/

namespace RwLog.Runtime.ScopedEngineCorrect

open Optimized DemandSemantics DecodedPlan

variable (plan : DecodedPlan) (M : Interp)

/-- Each successful production job starts from the rows of the precise
registered demands. Its assignments still satisfy the target key. -/
inductive Publication (rows : Demand → Assignment → Prop) : Demand → Assignment → Prop where
  | unit {demand σ} :
      plan.nodes[demand.pc]? = some .unit → Holds demand.key σ → Publication rows demand σ
  | equation {demand lhs rhs σ} :
      plan.nodes[demand.pc]? = some (.equation lhs rhs) →
      Holds demand.key σ → lhs.bind σ = rhs.bind σ → Publication rows demand σ
  | domain {demand term σ} :
      plan.nodes[demand.pc]? = some (.domain term) →
      Holds demand.key σ → term.bind σ ∈ M → Publication rows demand σ
  | choiceLeft {demand left right σ} :
      plan.nodes[demand.pc]? = some (.choice left right) →
      rows ⟨left, demand.key⟩ σ → Publication rows demand σ
  | choiceRight {demand left right σ} :
      plan.nodes[demand.pc]? = some (.choice left right) →
      rows ⟨right, demand.key⟩ σ → Publication rows demand σ
  | both {demand left right lhs rhs optional σ} :
      plan.nodes[demand.pc]? = some (.both left right) →
      Narrowed demand.key optional lhs → rows ⟨left, lhs⟩ σ → rows ⟨right, rhs⟩ σ →
      Publication rows demand σ
  | hide {demand body count bodyKey σ} {locals : Fin count → GTerm} :
      plan.nodes[demand.pc]? = some (.hide count body) →
      Shifted count demand.key bodyKey → rows ⟨body, bodyKey⟩ (σ.enter locals) →
      Publication rows demand σ
  | call {demand body left right bodyKey σ τ} :
      plan.nodes[demand.pc]? = some (.call body left right) →
      Holds demand.key σ → τ 0 = σ left → τ 1 = σ right → rows ⟨body, bodyKey⟩ τ →
      Publication rows demand σ

variable {plan M}

def SnapshotSupported (rows : Demand → Assignment → Prop) : Prop :=
  ∀ demand σ, rows demand σ → ∃ depth, Allowed plan M demand depth σ

private def ForgetKey (rows : Demand → Assignment → Prop) : DecodedPlan.Facts :=
  fun pc σ => ∃ key, rows ⟨pc, key⟩ σ

private theorem publication_consequence {rows : Demand → Assignment → Prop}
    {demand : Demand} {σ : Assignment} (event : Publication plan M rows demand σ) :
    plan.Consequence M (ForgetKey rows) demand.pc σ := by
  cases event with
  | unit read _ => exact .unit read
  | equation read _ equal => exact .equation read equal
  | domain read _ accepted => exact .domain read accepted
  | choiceLeft read row => exact .choiceLeft read ⟨_, row⟩
  | choiceRight read row => exact .choiceRight read ⟨_, row⟩
  | both read _ lhs rhs => exact .both read ⟨_, lhs⟩ ⟨_, rhs⟩
  | hide read _ row => exact .hide read ⟨_, row⟩
  | call read _ left right row => exact .call read left right ⟨_, row⟩

private theorem publication_key {rows : Demand → Assignment → Prop}
    (before : SnapshotSupported (plan := plan) (M := M) rows) {demand : Demand} {σ : Assignment}
    (event : Publication plan M rows demand σ) : Holds demand.key σ := by
  cases event with
  | unit _ key | equation _ key _ | domain _ key _ | call _ key _ _ _ => exact key
  | choiceLeft _ row | choiceRight _ row =>
    obtain ⟨_, exactRow⟩ := before _ _ row
    exact exactRow.1
  | both _ route lhs _ =>
    obtain ⟨_, exactRow⟩ := before _ _ lhs
    exact holds_subset route.preserves exactRow.1
  | hide _ shift row =>
    obtain ⟨_, exactRow⟩ := before _ _ row
    exact (shifted_holds shift _ _).mp exactRow.1

/-- Keyed publication is sound even when its inputs were obtained at
different recursive source depths. -/
theorem publication_supported {rows : Demand → Assignment → Prop}
    (before : SnapshotSupported (plan := plan) (M := M) rows) {demand : Demand} {σ : Assignment}
    (event : Publication plan M rows demand σ) :
    ∃ depth, Allowed plan M demand depth σ := by
  have unscoped : plan.Supported M (ForgetKey rows) := by
    rintro pc σ ⟨key, row⟩
    obtain ⟨depth, exactRow⟩ := before ⟨pc, key⟩ σ row
    exact ⟨depth, exactRow.2⟩
  obtain ⟨depth, derived⟩ := plan.consequence_supported unscoped (publication_consequence event)
  exact ⟨depth, publication_key before event, derived⟩

/-- A duplicate, a suppressed row, and any change to agenda metadata may
leave observations unchanged. Every new semantic assignment must be
accounted for by a checked publication from earlier observed rows. -/
def PublicationStep (plan : DecodedPlan) (M : Interp)
    (before after : Demand → Assignment → Prop) : Prop :=
  ∀ demand σ, after demand σ → before demand σ ∨ Publication plan M before demand σ

theorem publication_step_preserves {before after : Demand → Assignment → Prop}
    (sound : SnapshotSupported (plan := plan) (M := M) before)
    (update : PublicationStep plan M before after) :
    SnapshotSupported (plan := plan) (M := M) after := by
  intro demand σ observed
  rcases update demand σ observed with existing | emitted
  · exact sound demand σ existing
  · exact publication_supported sound emitted

theorem checked_trace_supported {observed : Observed} (start : ∀ demand σ, ¬ observed 0 demand σ)
    (transition : ∀ step, PublicationStep plan M (observed step) (observed (step + 1))) :
    Supported plan M observed := by
  intro horizon
  induction horizon with
  | zero => exact fun demand σ row => (start demand σ row).elim
  | succ step ih => exact publication_step_preserves ih (transition step)

end RwLog.Runtime.ScopedEngineCorrect
