import RwLog.Trusted.Semantics

/-!
# The epoch-1 reference denotation

The syntax and interpretation-indexed semantics below are the corresponding
definitions at tag `epoch-1` (commit `79098289dccd330bc81bae32ad5fc139009146f9`).
The translated program has an empty historical theory. Its interpretation
is fixed to the translation of the current program's sort interpretation.
-/

namespace RwLog.Epoch1

inductive Term (V : Type) where
  | var : V → Term V
  | sym : Sym → Term V
  | app : Term V → Term V → Term V

abbrev Pat := Term Nat
abbrev GTerm := Term Empty
abbrev Store := List Pat
abbrev Interp := Set GTerm

namespace Term

variable {V W : Type}

def bind (σ : V → Term W) : Term V → Term W
  | .var v => σ v
  | .sym f => .sym f
  | .app t u => .app (bind σ t) (bind σ u)

def vars : Term V → List V
  | .var v => [v]
  | .sym _ => []
  | .app t u => vars t ++ vars u

def ofSource : RwLog.Term V → Term V
  | .var v => .var v
  | .sym f => .sym f
  | .app t u => .app (ofSource t) (ofSource u)

def toSource : Term V → RwLog.Term V
  | .var v => .var v
  | .sym f => .sym f
  | .app t u => .app (toSource t) (toSource u)

@[simp] theorem toSource_ofSource (t : RwLog.Term V) : (ofSource t).toSource = t := by
  induction t <;> simp_all [ofSource, toSource]

@[simp] theorem ofSource_toSource (t : Term V) : ofSource t.toSource = t := by
  induction t <;> simp_all [ofSource, toSource]

theorem toSource_injective : Function.Injective (@toSource V) :=
  fun _ _ h => by simpa only [ofSource_toSource] using congrArg ofSource h

@[simp] theorem toSource_bind (σ : V → Term W) (t : Term V) :
    (t.bind σ).toSource = t.toSource.bind (fun v => (σ v).toSource) := by
  induction t <;> simp_all [bind, toSource]

end Term

inductive Body where
  | fail
  | conj (eqs : List (Pat × Pat)) (cs : List Pat)

structure TRule where
  heads : List Pat
  body : Body

abbrev Theory := List TRule

def Body.eqs : Body → List (Pat × Pat)
  | .fail => []
  | .conj eqs _ => eqs

def Body.atoms : Body → List Pat
  | .fail => []
  | .conj _ cs => cs

def TRule.WellFormed (ρ : TRule) : Prop :=
  (∀ c ∈ ρ.body.atoms, ∀ v ∈ c.vars, ∃ h ∈ ρ.heads, v ∈ h.vars) ∧
    (∀ e ∈ ρ.body.eqs, ∀ v ∈ e.1.vars ++ e.2.vars, ∃ h ∈ ρ.heads, v ∈ h.vars)

def Body.HoldsAt (M : Interp) (σ : Nat → GTerm) : Body → Prop
  | .fail => False
  | .conj eqs cs => (∀ e ∈ eqs, e.1.bind σ = e.2.bind σ) ∧ ∀ c ∈ cs, c.bind σ ∈ M

def TRule.HeadVar (ρ : TRule) (v : Nat) : Prop := ∃ h ∈ ρ.heads, v ∈ h.vars

def TRule.HoldsIn (M : Interp) (ρ : TRule) : Prop :=
  ∀ σ : Nat → GTerm, (∀ h ∈ ρ.heads, h.bind σ ∈ M) ↔
    ∃ τ : Nat → GTerm, (∀ v, ρ.HeadVar v → τ v = σ v) ∧ ρ.body.HoldsAt M τ

def Theory.Model (T : Theory) (M : Interp) : Prop := ∀ ρ ∈ T, ρ.HoldsIn M

structure Span where
  l : Pat
  r : Pat
  c : Store

def Span.ofSource (s : RwLog.Span) : Span :=
  ⟨Term.ofSource s.l, Term.ofSource s.r, s.c.map Term.ofSource⟩

inductive RelOf (S : Type) where
  | zero
  | span (s : S)
  | or (a b : RelOf S)
  | and (a b : RelOf S)
  | seq (a b : RelOf S)
  | conv (a : RelOf S)
  | call (n : Name)

abbrev Rel := RelOf Span

def RelOf.calls {S : Type} : RelOf S → List Name
  | .zero => []
  | .span _ => []
  | .or a b => calls a ++ calls b
  | .and a b => calls a ++ calls b
  | .seq a b => calls a ++ calls b
  | .conv a => calls a
  | .call n => [n]

def ofRel : RwLog.Rel → Rel
  | .zero => .zero
  | .span s => .span (Span.ofSource s)
  | .or a b => .or (ofRel a) (ofRel b)
  | .and a b => .and (ofRel a) (ofRel b)
  | .seq a b => .seq (ofRel a) (ofRel b)
  | .conv a => .conv (ofRel a)
  | .call n => .call n

@[simp] theorem calls_ofRel (q : RwLog.Rel) : (ofRel q).calls = q.calls := by
  induction q <;> simp_all [ofRel, RelOf.calls, RwLog.RelOf.calls]

structure ProgramOf (S : Type) where
  defs : List (Name × RelOf S)
  theory : Theory

abbrev Program := ProgramOf Span

def ProgramOf.body {S : Type} (P : ProgramOf S) (n : Name) : RelOf S :=
  ((P.defs.lookup n)).getD .zero

def ProgramOf.WellFormed (P : Program) (q : Rel) : Prop :=
  (P.defs.map Prod.fst).Nodup ∧
  (∀ n ∈ q.calls ++ (P.defs.flatMap fun d => d.2.calls), n ∈ P.defs.map Prod.fst) ∧
  ∀ ρ ∈ P.theory, ρ.WellFormed

def ofProgram (P : RwLog.Program) : Program :=
  ⟨P.defs.map fun d => (d.1, ofRel d.2), []⟩

theorem ofProgram_model (P : RwLog.Program) (M : Interp) : (ofProgram P).theory.Model M := by
  simp [ofProgram, Theory.Model]

theorem ofProgram_wellFormed {P : RwLog.Program} {q : RwLog.Rel} (h : P.WellFormed q) :
    (ofProgram P).WellFormed (ofRel q) := by
  have hsource := And.intro h.1 h.2.1
  simpa [ProgramOf.WellFormed, ofProgram, List.map_map, List.flatMap_map, Function.comp_def]
    using hsource

private theorem lookup_ofDefs (defs : List (Name × RwLog.Rel)) (n : Name) :
    (defs.map fun d => (d.1, ofRel d.2)).lookup n = (defs.lookup n).map ofRel := by
  induction defs with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨name, body⟩ := d
    simp only [List.map_cons, List.lookup, ih]
    cases n == name <;> rfl

@[simp] theorem body_ofProgram (P : RwLog.Program) (n : Name) :
    (ofProgram P).body n = ofRel (P.body n) := by
  simp only [ProgramOf.body, RwLog.ProgramOf.body, ofProgram, lookup_ofDefs]
  cases P.defs.lookup n <;> rfl

abbrev PRel := Set (GTerm × GTerm)

def PRel.comp (R S : PRel) : PRel := {p | ∃ m, (p.1, m) ∈ R ∧ (m, p.2) ∈ S}

def PRel.inv (R : PRel) : PRel := {p | (p.2, p.1) ∈ R}

def Span.denAt (M : Interp) (s : Span) : PRel :=
  {p | ∃ σ : Nat → GTerm, p.1 = s.l.bind σ ∧ p.2 = s.r.bind σ ∧ ∀ c ∈ s.c, c.bind σ ∈ M}

def denoteAt (M : Interp) (ρ : Name → PRel) : Rel → PRel
  | .zero => ∅
  | .span s => s.denAt M
  | .or a b => denoteAt M ρ a ∪ denoteAt M ρ b
  | .and a b => denoteAt M ρ a ∩ denoteAt M ρ b
  | .seq a b => (denoteAt M ρ a).comp (denoteAt M ρ b)
  | .conv a => (denoteAt M ρ a).inv
  | .call n => ρ n

theorem denoteAt_mono (M : Interp) {ρ ρ' : Name → PRel} (h : ρ ≤ ρ') :
    ∀ e, denoteAt M ρ e ⊆ denoteAt M ρ' e
  | .zero => le_rfl
  | .span _ => le_rfl
  | .or a b => Set.union_subset_union (denoteAt_mono M h a) (denoteAt_mono M h b)
  | .and a b => Set.inter_subset_inter (denoteAt_mono M h a) (denoteAt_mono M h b)
  | .seq a b => fun _ ⟨m, ha, hb⟩ => ⟨m, denoteAt_mono M h a ha, denoteAt_mono M h b hb⟩
  | .conv a => fun _ hp => denoteAt_mono M h a hp
  | .call n => h n

def ProgramOf.stepAt (P : Program) (M : Interp) : (Name → PRel) →o (Name → PRel) where
  toFun ρ n := denoteAt M ρ (P.body n)
  monotone' _ _ h n := denoteAt_mono M h (P.body n)

def ProgramOf.meaningAt (P : Program) (M : Interp) : Name → PRel := OrderHom.lfp (P.stepAt M)

def ProgramOf.semAt (P : Program) (M : Interp) (q : Rel) : PRel :=
  denoteAt M (P.meaningAt M) q

/-! ## Transport between the two ground-term types -/

def ofInterp (M : RwLog.Interp) : Interp := {t | t.toSource ∈ M}

def ofPairs (R : RwLog.PRel) : PRel :=
  {p | (p.1.toSource, p.2.toSource) ∈ R}

def toSourcePairs (R : PRel) : RwLog.PRel :=
  {p | (Term.ofSource p.1, Term.ofSource p.2) ∈ R}

@[simp] theorem toSourcePairs_ofPairs (R : RwLog.PRel) : toSourcePairs (ofPairs R) = R := by
  ext p
  simp [toSourcePairs, ofPairs]

@[simp] theorem ofPairs_toSourcePairs (R : PRel) : ofPairs (toSourcePairs R) = R := by
  ext p
  simp [toSourcePairs, ofPairs]

theorem ofPairs_mono : Monotone ofPairs := fun _ _ h _ hp => h hp

theorem toSourcePairs_mono : Monotone toSourcePairs := fun _ _ h _ hp => h hp

private theorem comp_ofPairs (R S : RwLog.PRel) :
    (ofPairs R).comp (ofPairs S) = ofPairs (R.comp S) := by
  ext ⟨x, z⟩
  change (∃ m : GTerm, (x.toSource, m.toSource) ∈ R ∧ (m.toSource, z.toSource) ∈ S) ↔
    ∃ m : RwLog.GTerm, (x.toSource, m) ∈ R ∧ (m, z.toSource) ∈ S
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m.toSource, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨Term.ofSource m, by simpa only [Term.toSource_ofSource] using hm⟩

theorem denAt_ofSpan (M : RwLog.Interp) (s : RwLog.Span) :
    (Span.ofSource s).denAt (ofInterp M) = ofPairs (s.denAt M) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨σ, hx, hy, hc⟩
    refine ⟨fun v => (σ v).toSource, ?_, ?_, ?_⟩
    · simpa [Span.ofSource] using congrArg Term.toSource hx
    · simpa [Span.ofSource] using congrArg Term.toSource hy
    · intro c hc'
      have h := hc (Term.ofSource c) (List.mem_map_of_mem hc')
      simpa [ofInterp] using h
  · rintro ⟨σ, hx, hy, hc⟩
    refine ⟨fun v => Term.ofSource (σ v), ?_, ?_, ?_⟩
    · apply Term.toSource_injective
      simpa [Span.ofSource] using hx
    · apply Term.toSource_injective
      simpa [Span.ofSource] using hy
    · intro c hc'
      change c ∈ s.c.map Term.ofSource at hc'
      obtain ⟨c', hmem, rfl⟩ := List.mem_map.mp hc'
      simpa [ofInterp] using hc c' hmem

theorem denoteAt_ofRel (M : RwLog.Interp) (ρ : Name → RwLog.PRel) (q : RwLog.Rel) :
    denoteAt (ofInterp M) (fun n => ofPairs (ρ n)) (ofRel q) = ofPairs (RwLog.denoteAt M ρ q) := by
  induction q with
  | zero => rfl
  | span s => exact denAt_ofSpan M s
  | or a b ha hb =>
    change _ ∪ _ = ofPairs (_ ∪ _)
    rw [ha, hb]
    rfl
  | and a b ha hb =>
    change _ ∩ _ = ofPairs (_ ∩ _)
    rw [ha, hb]
    rfl
  | seq a b ha hb =>
    change PRel.comp _ _ = ofPairs (RwLog.PRel.comp _ _)
    rw [ha, hb, comp_ofPairs]
  | conv a ha =>
    change PRel.inv _ = ofPairs (RwLog.PRel.inv _)
    rw [ha]
    rfl
  | call n => rfl

private theorem stepAt_ofProgram (P : RwLog.Program) (M : RwLog.Interp)
    (ρ : Name → RwLog.PRel) (n : Name) :
    (ofProgram P).stepAt (ofInterp M) (fun n' => ofPairs (ρ n')) n =
      ofPairs (P.stepAt M ρ n) := by
  change denoteAt (ofInterp M) (fun n' => ofPairs (ρ n')) ((ofProgram P).body n) =
    ofPairs (RwLog.denoteAt M ρ (P.body n))
  rw [body_ofProgram, denoteAt_ofRel]

/-- Constructor translation commutes with the least fixed point. -/
theorem meaningAt_ofProgram (P : RwLog.Program) (M : RwLog.Interp) :
    (ofProgram P).meaningAt (ofInterp M) = fun n => ofPairs (P.meaningAt M n) := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    intro n
    rw [stepAt_ofProgram]
    exact ofPairs_mono (congrFun (OrderHom.map_lfp (P.stepAt M)) n).le
  · let old := (ofProgram P).stepAt (ofInterp M)
    let ρ : Name → RwLog.PRel := fun n => toSourcePairs (OrderHom.lfp old n)
    have hlift : (fun n => ofPairs (ρ n)) = OrderHom.lfp old := by
      funext n
      simp [ρ]
    have hpre : P.stepAt M ρ ≤ ρ := by
      intro n
      have h := stepAt_ofProgram P M ρ n
      change old (fun n => ofPairs (ρ n)) n = _ at h
      rw [hlift, OrderHom.map_lfp] at h
      have h' := toSourcePairs_mono h.ge
      simpa [ρ] using h'
    intro n
    change ofPairs (OrderHom.lfp (P.stepAt M) n) ⊆ OrderHom.lfp old n
    have h := ofPairs_mono (OrderHom.lfp_le _ hpre n)
    simpa [ρ] using h

theorem semAt_ofProgram (P : RwLog.Program) (M : RwLog.Interp) (q : RwLog.Rel) :
    (ofProgram P).semAt (ofInterp M) (ofRel q) = ofPairs (P.semAt M q) := by
  simp only [ProgramOf.semAt, meaningAt_ofProgram, RwLog.ProgramOf.semAt, denoteAt_ofRel]

/-- Historical denotation at the current sort interpretation transports back
to the source query's ground-pair denotation. -/
theorem pairs_eq_reference (P : RwLog.Program) (q : RwLog.Rel) :
    P.pairs q = toSourcePairs ((ofProgram P).semAt (ofInterp P.sorts.interp) (ofRel q)) := by
  rw [semAt_ofProgram, toSourcePairs_ofPairs]
  rfl

end RwLog.Epoch1
