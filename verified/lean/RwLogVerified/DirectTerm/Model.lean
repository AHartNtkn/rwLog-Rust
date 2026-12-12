import RwLogVerified.DirectTerm.Views

/-! Mathematical finite-term meanings of delayed, immutable bindings. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_certificate.rwlog_term RwLog

theorem view_eq {left right : View} (term : left.term = right.term) (offset : left.offset = right.offset) :
    left = right := by
  cases left
  cases right
  cases term
  cases offset
  rfl

theorem head_unique {nodes : Slice Node} {width : Nat} {v : View} {a b : Head}
    (first : HeadAt nodes width v a) (second : HeadAt nodes width v b) : a = b := by
  cases a with
  | Var x =>
    obtain ⟨raw, loaded, code, _⟩ := first
    cases b with
    | Var y =>
      obtain ⟨other, read, mapped, _⟩ := second
      have same := view.Node.Var.inj (Option.some.inj (loaded.symm.trans read))
      subst other
      exact congrArg view.Head.Var (UScalar.eq_of_val_eq (code.trans mapped.symm))
    | Sym y => simp [HeadAt, loaded] at second
    | App l r => simp [HeadAt, loaded] at second
  | Sym x =>
    cases b with
    | Sym y => exact congrArg view.Head.Sym (view.Node.Sym.inj (Option.some.inj (first.symm.trans second)))
    | Var y => simp [HeadAt, show nodes.val[v.term.val]? = some (.Sym x) from first] at second
    | App l r => simp [HeadAt, show nodes.val[v.term.val]? = some (.Sym x) from first] at second
  | App l r =>
    obtain ⟨loaded, offsetL, offsetR, _, _⟩ := first
    cases b with
    | Var y => simp [HeadAt, loaded] at second
    | Sym y => simp [HeadAt, loaded] at second
    | App otherL otherR =>
      obtain ⟨read, sameL, sameR, _, _⟩ := second
      obtain ⟨left, right⟩ := view.Node.App.inj (Option.some.inj (loaded.symm.trans read))
      exact congrArg₂ view.Head.App (view_eq left (offsetL.trans sameL.symm))
        (view_eq right (offsetR.trans sameR.symm))

theorem term_unique {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {v : View} {a b : Pat}
    (first : TermAt nodes symbol width v a) (second : TermAt nodes symbol width v b) : a = b := by
  induction first generalizing b with
  | var atVar =>
    cases second with
    | var other =>
      cases head_unique atVar other
      rfl
    | sym other => cases head_unique atVar other
    | app other _ _ => cases head_unique atVar other
  | sym atSymbol =>
    cases second with
    | var other => cases head_unique atSymbol other
    | sym other =>
      cases head_unique atSymbol other
      rfl
    | app other _ _ => cases head_unique atSymbol other
  | app atApp _ _ ihl ihr =>
    cases second with
    | var other => cases head_unique atApp other
    | sym other => cases head_unique atApp other
    | app other hl hr =>
      obtain ⟨rfl, rfl⟩ := view.Head.App.inj (head_unique atApp other)
      exact congrArg₂ RwLog.Term.app (ihl hl) (ihr hr)

theorem TermAt.variables_lt {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {view : View} {pattern : Pat} (decoded : TermAt nodes symbol width view pattern) :
    ∀ slot ∈ pattern.vars, slot < width := by
  induction decoded with
  | var root =>
    obtain ⟨_, _, _, bound⟩ := root
    simpa [Term.vars] using bound
  | sym _ => simp [Term.vars]
  | app _ _ _ first second =>
    intro slot present
    rcases List.mem_append.mp present with left | right
    · exact first slot left
    · exact second slot right

/-- A view can be read in any scope containing all of its decoded slots. -/
theorem TermAt.in_scope {nodes : Slice Node} {symbol : Nat → Sym} {width target : Nat}
    {view : View} {pattern : Pat} (decoded : TermAt nodes symbol width view pattern)
    (fits : ∀ slot ∈ pattern.vars, slot < target) : TermAt nodes symbol target view pattern := by
  induction decoded with
  | var root =>
    obtain ⟨raw, present, offset, _⟩ := root
    exact .var ⟨raw, present, offset, fits _ (by simp [Term.vars])⟩
  | sym root => exact .sym root
  | app root _ _ left right =>
    exact .app root (left fun slot present => fits slot (List.mem_append_left _ present))
      (right fun slot present => fits slot (List.mem_append_right _ present))

/-- Moving a view between local scopes adds its offset to each slot. The
same arena handles and child order are retained throughout the term. -/
theorem TermAt.relocate {nodes : Slice Node} {symbol : Nat → Sym} {width wide : Nat}
    {original : View} {pattern : Pat} (decoded : TermAt nodes symbol width original pattern)
    (shift : Usize) (delta : Nat) (offset : shift.val = delta + original.offset.val)
    (fits : delta + width ≤ wide) (capacity : wide ≤ 2^UScalarTy.Usize.numBits) :
    TermAt nodes symbol wide ⟨original.term, shift⟩ (pattern.rename (delta + ·)) := by
  induction decoded with
  | @var view slot root =>
    obtain ⟨raw, read, index, bound⟩ := root
    let code := Usize.ofNatCore (delta + slot.val) (by omega)
    have codeAt : code.val = delta + slot.val := Usize.ofNatCore_val_eq _
    change TermAt nodes symbol wide ⟨view.term, shift⟩ (.var (delta + slot.val))
    rw [← codeAt]
    exact .var ⟨raw, read, (show code.val = shift.val + raw.val by omega), by omega⟩
  | sym root => exact .sym root
  | @app view left right first second root hl hr ihl ihr =>
    obtain ⟨read, offsetL, offsetR, beforeL, beforeR⟩ := root
    have leftAt := ihl (offsetL.symm ▸ offset)
    have rightAt := ihr (offsetR.symm ▸ offset)
    exact .app (left := ⟨left.term, shift⟩) (right := ⟨right.term, shift⟩)
      ⟨read, rfl, rfl, beforeL, beforeR⟩ leftAt rightAt

theorem TermAt.widen {nodes : Slice Node} {symbol : Nat → Sym} {width wide : Nat}
    {view : View} {pattern : Pat} (decoded : TermAt nodes symbol width view pattern)
    (fits : width ≤ wide) (capacity : wide ≤ 2^UScalarTy.Usize.numBits) :
    TermAt nodes symbol wide view pattern := by
  obtain ⟨handle, offset⟩ := view
  simpa [Term.rename] using decoded.relocate offset 0 (Nat.zero_add _).symm
    (by simpa using fits) capacity

/-- A recognized unary guard refers to the same symbol and local variable
in the mathematical term decoded from the arena. -/
theorem unary_local_term {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {term code slot : Usize} {pattern : Pat}
    (decoded : TermAt nodes symbol width ⟨term, 0#usize⟩ pattern)
    (found : UnaryLocalAt nodes term code slot) (inside : slot.val < width) :
    pattern = .app (.sym (symbol code.val)) (.var slot.val) := by
  obtain ⟨function, argument, stored, constructor, slotRead⟩ := found
  cases decoded with
  | var root => simp [HeadAt, stored] at root
  | sym root => simp [HeadAt, stored] at root
  | app root left right =>
    obtain ⟨observed, _, rightOffset, _, _⟩ := root
    obtain ⟨first, second⟩ := view.Node.App.inj (Option.some.inj (observed.symm.trans stored))
    apply congrArg₂ RwLog.Term.app
    · apply term_unique left
      exact .sym (by simpa [HeadAt, first] using constructor)
    · apply term_unique right
      refine .var (slot := slot) ⟨slot, ?_, ?_, inside⟩
      · simpa [second] using slotRead
      · have zero : (0#usize : Usize).val = 0 := rfl
        simp [rightOffset, zero]

abbrev Slots := List (Option View)

def slot (environment : Slots) (index : Nat) : Option View := environment[index]?.getD none

def Free (environment : Slots) (term : Pat) : Prop := ∀ x ∈ term.vars, slot environment x = none

def Satisfies {W : Type} (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat)
    (environment : Slots) (σ : Nat → RwLog.Term W) : Prop :=
  ∀ x rhs, slot environment x = some rhs →
    ∃ t, TermAt nodes symbol width rhs t ∧ σ x = t.bind σ

structure Model (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (environment : Slots)
    (θ : Nat → Pat) : Prop where
  identity : ∀ x, slot environment x = none → θ x = .var x
  normal : ∀ x, Free environment (θ x)
  solves : Satisfies nodes symbol width environment θ
  factors : ∀ {W : Type} (σ : Nat → RwLog.Term W), Satisfies nodes symbol width environment σ →
    ∀ x, (θ x).bind σ = σ x

theorem Model.empty (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (environment : Slots)
    (unused : ∀ x, slot environment x = none) : Model nodes symbol width environment RwLog.Term.var := by
  constructor
  · intro _ _
    rfl
  · intro x y h
    exact unused y
  · intro x rhs taken
    simp [unused x] at taken
  · intro W σ _ x
    rfl

namespace Model

theorem bind_free {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots} {θ : Nat → Pat}
    (known : Model nodes symbol width env θ) (t : Pat) : Free env (t.bind θ) := by
  induction t with
  | var x => exact known.normal x
  | sym f => simp [Free, RwLog.Term.vars]
  | app a b ha hb =>
    intro x seen
    exact (List.mem_append.mp seen).elim (ha x) (hb x)

private theorem slot_set (env : Slots) (index : Nat) (rhs : View) (i : Nat) (inside : index < env.length) :
    slot (env.set index (some rhs)) i = if i = index then some rhs else slot env i := by
  by_cases equal : i = index
  · subst i
    simp [slot, inside]
  · simp [slot, List.getElem?_set_ne, equal, Ne.symm equal]

theorem satisfies_insert {W : Type} {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {env : Slots} {x : Nat} {rhs : View} {t : Pat} {σ : Nat → RwLog.Term W}
    (inside : x < env.length) (unused : slot env x = none) (represented : TermAt nodes symbol width rhs t) :
    Satisfies nodes symbol width (env.set x (some rhs)) σ ↔
      Satisfies nodes symbol width env σ ∧ σ x = t.bind σ := by
  constructor
  · intro changed
    have read := changed x rhs (by simp [slot_set, inside])
    obtain ⟨other, known, exactValue⟩ := read
    refine ⟨?_, (term_unique known represented) ▸ exactValue⟩
    intro i entry found
    have distinct : i ≠ x := by rintro rfl; simp [unused] at found
    exact changed i entry (by simp [slot_set, distinct, inside, found])
  · rintro ⟨old, equation⟩ i entry found
    by_cases same : i = x
    · subst i
      have exactEntry : rhs = entry := Option.some.inj (by simpa [slot_set, inside] using found)
      subst entry
      exact ⟨t, represented, equation⟩
    · exact old i entry (by simpa [slot_set, inside, same] using found)

theorem insert {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots} {θ : Nat → Pat}
    (known : Model nodes symbol width env θ) {x : Nat} {rhs : View} {t : Pat}
    (inside : x < env.length) (unused : slot env x = none) (represented : TermAt nodes symbol width rhs t)
    (acyclic : x ∉ (t.bind θ).vars) : Model nodes symbol width (env.set x (some rhs))
      (fun i => (θ i).bind (RwLog.Term.single x (t.bind θ))) := by
  let u := t.bind θ
  let θ' := fun i => (θ i).bind (RwLog.Term.single x u)
  have xShape := known.identity x unused
  have uFree := known.bind_free t
  have uFixed : u.bind (RwLog.Term.single x u) = u := RwLog.Term.bind_single_of_not_mem acyclic
  constructor
  · intro i free
    have different : i ≠ x := by
      intro same
      subst i
      simp [slot_set, inside] at free
    have earlier : slot env i = none := by simpa [slot_set, inside, different] using free
    simp [known.identity i earlier, RwLog.Term.single, different]
  · intro i y member
    rw [slot_set _ _ _ _ inside, ite_eq_right]
    · rcases RwLog.Term.vars_bind_single y member with ⟨prior, _⟩ | included
      · exact known.normal i y prior
      · exact uFree y included
    · intro same
      subst y
      rcases RwLog.Term.vars_bind_single x member with ⟨_, different⟩ | included
      · exact different rfl
      · exact acyclic included
  · apply (satisfies_insert inside unused represented).mpr
    refine ⟨?_, ?_⟩
    · intro i entry found
      obtain ⟨old, oldTerm, correct⟩ := known.solves i entry found
      refine ⟨old, oldTerm, ?_⟩
      change (θ i).bind (RwLog.Term.single x u) = old.bind θ'
      rw [correct, RwLog.Term.bind_bind]
    · change (θ x).bind (RwLog.Term.single x u) = t.bind θ'
      rw [← RwLog.Term.bind_bind, xShape, uFixed]
      simp [RwLog.Term.single]
  · intro W σ updated i
    obtain ⟨earlier, extra⟩ := (satisfies_insert inside unused represented).mp updated
    have eq : σ x = u.bind σ := extra.trans (by
      unfold u
      rw [RwLog.Term.bind_bind]
      exact (RwLog.Term.bind_congr (fun y _ => known.factors σ earlier y)).symm)
    change ((θ i).bind (RwLog.Term.single x u)).bind σ = σ i
    rw [RwLog.bind_single_bind eq]
    exact known.factors σ earlier i

end Model

end RwLogVerified.Runtime.Term
