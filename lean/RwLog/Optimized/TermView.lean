import RwLog.Optimized.UnaryContext

/-!
# Scoped term views

An immutable template keeps local variable slots. A scope applied to a template
changes their identity without walking the template. A binding environment uses
those scoped identities and interprets its substitutions in order.

The head read of a compressed unary context leaves its child compressed. Forcing
a whole view is a separate operation that returns a source term.
-/

namespace RwLog.Optimized.TermView

open RwLog

abbrev Scope := Nat
abbrev Slot := Nat

structure ScopedVar where
  scope : Scope
  slot : Slot
  deriving DecidableEq, Repr

abbrev ScopedTerm := Term ScopedVar

theorem ScopedVar.eq_iff {a b : ScopedVar} :
    a = b ↔ a.scope = b.scope ∧ a.slot = b.slot := by
  cases a
  cases b
  simp

theorem scopes_disjoint {s₁ s₂ : Scope} (h : s₁ ≠ s₂) (i j : Slot) :
    ScopedVar.mk s₁ i ≠ ScopedVar.mk s₂ j :=
  fun he => h (congrArg ScopedVar.scope he)

inductive Template where
  | slot : Slot → Template
  | sym : Sym → Template
  | app : Template → Template → Template
  | uniform : UnaryContext.Context → Template → Template
  deriving Repr

namespace Template

variable {V W : Type}

/-- Expand a template while applying its local slot interpretation in one pass. -/
def expandWith (σ : Slot → Term V) : Template → Term V
  | .slot i => σ i
  | .sym f => .sym f
  | .app l r => .app (expandWith σ l) (expandWith σ r)
  | .uniform c tail => UnaryContext.denote c (expandWith σ tail)

theorem bind_expandWith (σ : Slot → Term V) (τ : V → Term W) (t : Template) :
    (expandWith σ t).bind τ = expandWith (fun i => (σ i).bind τ) t := by
  induction t with
  | slot _ => rfl
  | sym _ => rfl
  | app _ _ ih₁ ih₂ => simp [expandWith, ih₁, ih₂]
  | uniform c tail ih =>
    rw [expandWith, UnaryContext.denote_bind, ih, expandWith]

/-- The slots used by a template, including those in the tail of a context. -/
def localSlots : Template → List Slot
  | .slot i => [i]
  | .sym _ => []
  | .app a b => localSlots a ++ localSlots b
  | .uniform _ tail => localSlots tail

theorem expandWith_congr {σ τ : Slot → Term V} (t : Template)
    (h : ∀ i ∈ t.localSlots, σ i = τ i) : t.expandWith σ = t.expandWith τ := by
  induction t with
  | slot i => exact h i (by simp [localSlots])
  | sym _ => rfl
  | app a b ih₁ ih₂ =>
    rw [expandWith, expandWith, ih₁, ih₂]
    · intro i hi
      exact h i (by simp [localSlots, hi])
    · intro i hi
      exact h i (by simp [localSlots, hi])
  | uniform _ _ ih =>
    rw [expandWith, expandWith, ih h]

def ground (t : Template) : Bool := t.localSlots.isEmpty

private theorem vars_wrap (f : Sym) (n : Nat) (t : Term V) :
    (UnaryContext.wrap f n t).vars = t.vars := by
  induction n with
  | zero => rfl
  | succ n ih => simp [UnaryContext.wrap, Term.vars, ih]

theorem vars_expandWith_var (f : Slot → V) (t : Template) :
    (expandWith (fun i => Term.var (f i)) t).vars = t.localSlots.map f := by
  induction t with
  | slot _ => rfl
  | sym _ => rfl
  | app _ _ ih₁ ih₂ => simp [expandWith, localSlots, Term.vars, ih₁, ih₂]
  | uniform _ _ ih => simpa [expandWith, localSlots, UnaryContext.denote, vars_wrap] using ih

end Template

/-- A finite binding frame is looked up from its newest entry. -/
def frameLookup (v : ScopedVar) : List (ScopedVar × ScopedTerm) → ScopedTerm
  | [] => .var v
  | (key, value) :: entries => if v = key then value else frameLookup v entries

inductive Environment where
  | identity : Environment
  | frame : List (ScopedVar × ScopedTerm) → Environment
  | compose : Environment → Environment → Environment
  deriving Repr

/-- Interpret a variable in a snapshot. A composed environment applies its
earlier substitution before its later substitution. -/
def Environment.resolve (env : Environment) (v : ScopedVar) : ScopedTerm :=
  match env with
  | .identity => .var v
  | .frame entries => frameLookup v entries
  | .compose earlier later => (earlier.resolve v).bind later.resolve

theorem frameLookup_hit (v : ScopedVar) (value : ScopedTerm)
    (entries : List (ScopedVar × ScopedTerm)) :
    frameLookup v ((v, value) :: entries) = value := by
  simp [frameLookup]

theorem frameLookup_miss {v key : ScopedVar} (h : v ≠ key)
    (value : ScopedTerm) (entries : List (ScopedVar × ScopedTerm)) :
    frameLookup v ((key, value) :: entries) = frameLookup v entries := by
  simp [frameLookup, h]

theorem frameLookup_disjoint_scope {scope₁ scope₂ : Scope} (h : scope₁ ≠ scope₂)
    (i j : Slot) (value : ScopedTerm) (entries : List (ScopedVar × ScopedTerm)) :
    frameLookup ⟨scope₁, i⟩ ((⟨scope₂, j⟩, value) :: entries) =
      frameLookup ⟨scope₁, i⟩ entries :=
  frameLookup_miss (scopes_disjoint h i j) value entries

theorem Environment.resolve_assoc (a b c : Environment) (v : ScopedVar) :
    ((a.compose b).compose c).resolve v = (a.compose (b.compose c)).resolve v := by
  simp [Environment.resolve]

structure View where
  template : Template
  scope : Scope
  deriving Repr

def View.force (v : View) (env : Environment := .identity) : ScopedTerm :=
  v.template.expandWith fun slot => env.resolve ⟨v.scope, slot⟩

/-- A new scope reuses the same template and preserves its local slot numbers. -/
def View.inScope (v : View) (scope : Scope) : View :=
  { v with scope }

theorem View.force_inScope (v : View) (scope : Scope) (env : Environment) :
    (v.inScope scope).force env = v.template.expandWith (fun i => env.resolve ⟨scope, i⟩) :=
  rfl

theorem View.force_compose (v : View) (earlier later : Environment) :
    v.force (earlier.compose later) = (v.force earlier).bind later.resolve := by
  simp [View.force, Environment.resolve, Template.bind_expandWith]

/-- A binding in a different scope leaves every slot in this view unchanged. -/
theorem View.force_other_scope_frame (v : View) {scope : Scope}
    (h : v.scope ≠ scope) (slot : Slot) (value : ScopedTerm)
    (entries : List (ScopedVar × ScopedTerm)) :
    v.force (.frame ((⟨scope, slot⟩, value) :: entries)) = v.force (.frame entries) := by
  apply Template.expandWith_congr
  intro i _
  exact frameLookup_disjoint_scope h i slot value entries

theorem View.force_vars (v : View) :
    (v.force).vars = v.template.localSlots.map (ScopedVar.mk v.scope) :=
  Template.vars_expandWith_var _ _

theorem View.force_ground (v : View) :
    v.template.ground = true ↔ (v.force).vars = [] := by
  simp [Template.ground, View.force_vars]

theorem View.force_var_scope {v : View} {x : ScopedVar} (h : x ∈ v.force.vars) :
    x.scope = v.scope := by
  rw [View.force_vars] at h
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
  rfl

theorem View.force_disjoint_scopes {v w : View} (h : v.scope ≠ w.scope) (x : ScopedVar) :
    x ∈ v.force.vars → x ∉ w.force.vars :=
  fun hv hw => h ((View.force_var_scope hv).symm.trans (View.force_var_scope hw))

inductive Head where
  | var : ScopedVar → Head
  | sym : Sym → Head
  | app : View → View → Head
  deriving Repr

def Head.force (env : Environment) : Head → ScopedTerm
  | .var x => env.resolve x
  | .sym f => .sym f
  | .app a b => .app (a.force env) (b.force env)

private def readIn (scope : Scope) : Template → Head
  | .slot i => .var ⟨scope, i⟩
  | .sym f => .sym f
  | .app a b => .app ⟨a, scope⟩ ⟨b, scope⟩
  | .uniform ⟨_, 0⟩ tail => readIn scope tail
  | .uniform ⟨f, n + 1⟩ tail => .app ⟨.sym f, scope⟩ ⟨.uniform ⟨f, n⟩ tail, scope⟩

def View.read (v : View) : Head :=
  readIn v.scope v.template

private theorem readIn_force (scope : Scope) (t : Template) (env : Environment) :
    Head.force env (readIn scope t) = View.force ⟨t, scope⟩ env := by
  induction t with
  | slot _ => rfl
  | sym _ => rfl
  | app _ _ _ _ => rfl
  | uniform c tail ih =>
    rcases c with ⟨f, _ | n⟩
    · exact ih
    · rfl

theorem View.read_force (v : View) (env : Environment) :
    v.read.force env = v.force env :=
  readIn_force v.scope v.template env

/-- Two occurrences of the slot in this scope share the same binding key. -/
theorem View.read_repeated_slot (scope : Scope) (slot : Slot) :
    View.read ⟨.app (.slot slot) (.slot slot), scope⟩ =
      .app ⟨.slot slot, scope⟩ ⟨.slot slot, scope⟩ ∧
    View.read ⟨.slot slot, scope⟩ = .var ⟨scope, slot⟩ := ⟨rfl, rfl⟩

/-- The head read of a nonempty uniform context returns one wrapper and
a view for the rest. The view retains both its compressed tail and scope. -/
theorem View.read_uniform_succ (f : Sym) (n : Nat) (tail : Template) (scope : Scope) :
    View.read ⟨.uniform ⟨f, n + 1⟩ tail, scope⟩ =
      .app ⟨.sym f, scope⟩ ⟨.uniform ⟨f, n⟩ tail, scope⟩ := rfl

/-- The handle records a template index and its instantiation scope. -/
structure Handle where
  templateId : Nat
  scope : Scope
  deriving DecidableEq, Repr

def Handle.resolve (h : Handle) (templates : Array Template) : Option View :=
  templates[h.templateId]?.map fun template => ⟨template, h.scope⟩

def Handle.read (h : Handle) (templates : Array Template) : Option Head :=
  (h.resolve templates).map View.read

def Handle.force (h : Handle) (templates : Array Template) (env : Environment) :
    Option ScopedTerm :=
  (h.resolve templates).map (fun v => v.force env)

theorem Handle.read_force (h : Handle) (templates : Array Template) (env : Environment) :
    (h.read templates).map (Head.force env) = h.force templates env := by
  unfold Handle.read Handle.force
  cases h.resolve templates with
  | none => rfl
  | some v => simp [View.read_force]

end RwLog.Optimized.TermView
