import RwLogVerified.Refutation

/-! Solve factorization of a finite equation system from a checked
substitution tape and definitions of its fresh result-scope variables. -/

namespace RwLogVerified.Generality

open Aeneas Aeneas.Std Result RwLog
open rwlog_certificate (Image ImageReason)
open rwlog_certificate.refutation (Equation EqualityStep ScopedTerm)
open rwlog_certificate.generality
open Refutation (Node Var Holds Premises Prefix decodeScoped)

private theorem slice_get {T : Type} (xs : Slice T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) xs i = .ok xs.val[i.val]? := rfl

def ProcessorScope (first second scope : Usize) : Prop := scope = first ∨ scope = second

private theorem original_scope_spec (scope first second : Usize) :
    original_scope scope first second ⦃ out => out = true ↔ ProcessorScope first second scope ⦄ := by
  unfold original_scope ProcessorScope
  split <;> simp_all

def EntryAt (nodes : Slice Node) (count : Nat) (result first second : Usize) (i : Nat)
    (eq : Equation) : Prop :=
  if i < count then
    ProcessorScope first second eq.left.scope ∧ ProcessorScope first second eq.right.scope
  else
    eq.left.scope = result ∧ ProcessorScope first second eq.right.scope ∧
    ∃ slot sourceSlot, nodes.val[eq.left.term.val]? = some (.Var slot) ∧
      nodes.val[eq.right.term.val]? = some (.Var sourceSlot) ∧ slot.val = i - count

private def Entries (nodes : Slice Node) (eqs : Slice Equation) (count : Nat) (result first second : Usize)
    (n : Nat) : Prop :=
  ∀ i < n, ∀ eq, eqs.val[i]? = some eq → EntryAt nodes count result first second i eq

private theorem step_entries {nodes : Slice Node} {eqs : Slice Equation} {count i after : Nat} {result first second : Usize}
    {eq : Equation} (before : Entries nodes eqs count result first second i)
    (advanced : after = i + 1) (read : eqs.val[i]? = some eq) (entry : EntryAt nodes count result first second i eq) :
    Entries nodes eqs count result first second after := by
  intro j bound selected present
  by_cases prior : j < i
  · exact before j prior _ present
  · have same : j = i := by omega
    subst j
    rw [read] at present
    cases present
    exact entry

private theorem assumptions_loop_spec (nodes : Slice Node) (eqs : Slice Equation)
    (count result first second : Usize) :
    check_assumptions_loop nodes eqs count result first second 0#usize ⦃ out =>
      out = true → Entries nodes eqs count.val result first second eqs.val.length ⦄ := by
  unfold check_assumptions_loop
  apply loop.spec_decr_nat (fun i : Usize => eqs.val.length - i.val)
    (fun i => i.val ≤ eqs.val.length ∧ Entries nodes eqs count.val result first second i.val)
  · intro i ⟨bound, prior⟩
    unfold check_assumptions_loop.body
    dsimp only
    split
    · have inside : i.val < eqs.val.length := by scalar_tac
      step with Slice.index_usize_spec eqs i inside as ⟨eq, indexed⟩
      have read : eqs.val[i.val]? = some eq := List.getElem?_eq_some_iff.mpr ⟨inside, indexed.symm⟩
      split
      · have written : i.val < count.val := by scalar_tac
        step with original_scope_spec eq.left.scope first second as ⟨left, leftAt⟩
        cases left with
        | false => simp
        | true =>
          simp only [ite_true]
          step with original_scope_spec eq.right.scope first second as ⟨right, rightAt⟩
          cases right with
          | false => simp
          | true =>
            simp only [ite_true]
            step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
            refine ⟨by omega, step_entries prior tick read ?_, by omega⟩
            simpa only [EntryAt, written, ite_true] using And.intro (leftAt.mp rfl) (rightAt.mp rfl)
      · have isAlias : ¬ i.val < count.val := by scalar_tac
        split
        · simp
        · rename_i leftScope
          have leftExact : eq.left.scope = result := UScalar.eq_of_val_eq (by simpa using leftScope)
          step with original_scope_spec eq.right.scope first second as ⟨right, rightAt⟩
          cases right with
          | false => simp
          | true =>
            simp only [ite_true, slice_get, bind_ok]
            cases lhs : nodes.val[eq.left.term.val]? <;> cases rhs : nodes.val[eq.right.term.val]? <;> simp
            rename_i l r
            cases l <;> cases r <;> simp
            case Var.Var slot sourceSlot =>
              step with Usize.sub_spec (x := i) (y := count) (by scalar_tac) as ⟨offset, value⟩
              split
              · rename_i slotAt
                have same : slot.val = offset.val := slotAt
                step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
                refine ⟨by omega, step_entries prior tick read ?_, by omega⟩
                simp only [EntryAt, isAlias, ite_false]
                exact ⟨leftExact, rightAt.mp rfl, slot, sourceSlot, lhs, rhs, same.trans value⟩
              · simp
    · have atEnd : i.val = eqs.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => atEnd ▸ prior)
  · simp [Entries]

structure AssumptionsAt (nodes : Slice Node) (eqs : Slice Equation) (count : Nat) (result first second : Usize) : Prop where
  fresh : ¬ ProcessorScope first second result
  bounded : count ≤ eqs.val.length
  entries : Entries nodes eqs count result first second eqs.val.length

private theorem assumptions_spec (nodes : Slice Node) (eqs : Slice Equation) (count result first second : Usize) :
    check_assumptions nodes eqs count result first second ⦃ out =>
      out = true → AssumptionsAt nodes eqs count.val result first second ⦄ := by
  unfold check_assumptions
  split
  · simp
  · step with original_scope_spec result first second as ⟨present, checked⟩
    cases present with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · simp
      · have countFits : count.val ≤ eqs.val.length := by scalar_tac
        exact WP.spec_mono (assumptions_loop_spec nodes eqs count result first second)
          (fun _ h yes => ⟨fun known => Bool.false_ne_true (checked.mpr known), countFits, h yes⟩)

abbrev ImageEquation (scope result : Usize) (image : Image) : Equation :=
  ⟨⟨image.template, scope⟩, ⟨image.output, result⟩⟩

private def Covered (tape : Slice EqualityStep) (scope result : Usize) (images : Slice Image) (n : Nat) : Prop :=
  ∀ i < n, ∀ image, images.val[i]? = some image → image.reason = .Slot →
    ∃ (j : Nat) (inference : EqualityStep), tape.val[j]? = some inference ∧ inference.equation = ImageEquation scope result image

private theorem step_covered {tape : Slice EqualityStep} {scope result : Usize} {images : Slice Image} {i after : Nat}
    {image : Image} (before : Covered tape scope result images i) (advanced : after = i + 1)
    (read : images.val[i]? = some image)
    (entry : image.reason = .Slot → ∃ (j : Nat) (inference : EqualityStep), tape.val[j]? = some inference ∧ inference.equation = ImageEquation scope result image) :
    Covered tape scope result images after := by
  intro j bound selected present leaf
  by_cases prior : j < i
  · exact before j prior _ present leaf
  · have same : j = i := by omega
    subst j
    rw [read] at present
    cases present
    exact entry leaf

private theorem scope_spec (nodes : Slice Node) (tape : Slice EqualityStep) (result scope : Usize)
    (images : Slice Image) (proofs : Slice Usize) :
    check_scope nodes tape result scope images proofs ⦃ out =>
      out = true → Covered tape scope result images images.val.length ⦄ := by
  unfold check_scope check_scope_loop
  apply loop.spec_decr_nat (fun p : Usize × Usize => images.val.length - p.1.val)
    (fun (i, proof) => i.val ≤ images.val.length ∧ proof.val ≤ proofs.val.length ∧ Covered tape scope result images i.val)
  · rintro ⟨i, proof⟩ ⟨bound, proofBound, prior⟩
    unfold check_scope_loop.body
    dsimp only
    split
    · have inside : i.val < images.val.length := by scalar_tac
      step with Slice.index_usize_spec images i inside as ⟨candidate, indexed⟩
      have read : images.val[i.val]? = some candidate := List.getElem?_eq_some_iff.mpr ⟨inside, indexed.symm⟩
      cases reason : candidate.reason with
      | Symbol | Application _ _ =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
        exact ⟨by omega, proofBound, step_covered prior tick read (by simp [reason]), by omega⟩
      | Slot =>
        simp only [bind_ok, ite_true, slice_get]
        cases raw : nodes.val[candidate.template.val]? with
        | none => simp
        | some node =>
          cases node with
          | Sym _ | App _ _ => simp
          | Var _ =>
            cases chosen : proofs.val[proof.val]? with
            | none => simp
            | some index =>
              cases proofAt : tape.val[index.val]? with
              | none => simp [proofAt]
              | some step =>
                simp only [proofAt]
                step with Refutation.same_equation_spec step.equation (ImageEquation scope result candidate) as ⟨accepted, checked⟩
                cases accepted with
                | false => simp
                | true =>
                  simp only [ite_true]
                  have available := (List.getElem?_eq_some_iff.mp chosen).1
                  step with Usize.add_spec (x := proof) (y := 1#usize) (by scalar_tac) as ⟨proofAfter, proofTick⟩
                  step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
                  exact ⟨by omega, by omega, step_covered prior tick read (fun _ => ⟨index.val, step, proofAt, checked.mp rfl⟩),
                    by omega⟩
    · have atEnd : i.val = images.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ => atEnd ▸ prior)
  · simp [Covered]

/-- The source owns precisely the ordered prefix before result-slot definitions. -/
def OriginalPremises {V : Type} (derivation : Derivation) (term : Usize → Pat) (seed : Var → Term V) : Prop :=
  ∀ i < derivation.original_count.val, ∀ eq, derivation.equations.val[i]? = some eq → Holds term seed eq

def extend {V : Type} (derivation : Derivation) (term : Usize → Pat) (seed : Var → Term V) (loc : Var) : Term V :=
  if loc.1 = derivation.result_scope then
    match derivation.equations.val[derivation.original_count.val + loc.2]? with
    | none => seed loc
    | some equation => (decodeScoped term equation.right).bind seed
  else seed loc

private theorem fresh {first second result scope : Usize} (fresh : ¬ ProcessorScope first second result)
    (old : ProcessorScope first second scope) : scope ≠ result :=
  fun same => fresh (same ▸ old)

private theorem preserved_scope {V : Type} (d : Derivation) (term : Usize → Pat) (seed : Var → Term V)
    (root : ScopedTerm) (before : root.scope ≠ d.result_scope) :
    (decodeScoped term root).bind (extend d term seed) = (decodeScoped term root).bind seed := by
  unfold decodeScoped
  induction term root.term with
  | var slot => simp [Term.rename, extend, before]
  | sym symbol => simp [Term.rename]
  | app lhs rhs left right => simp [Term.rename, Term.bind_app] at left right ⊢; exact ⟨left, right⟩

private theorem selected_assumptions {V : Type} {nodes : Slice Node} (d : Derivation) (first second : Usize)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : Images.ArenaAt nodes spell term)
    (accepted : AssumptionsAt nodes d.equations d.original_count.val d.result_scope first second)
    (seed : Var → Term V) (holds : OriginalPremises d term seed) :
    Premises d.equations term (extend d term seed) := by
  intro equation member
  obtain ⟨i, bound, read⟩ := List.getElem_of_mem member
  have known : d.equations.val[i]? = some equation := List.getElem?_eq_some_iff.mpr ⟨bound, read⟩
  have selected := accepted.entries i bound equation known
  by_cases written : i < d.original_count.val
  · simp only [EntryAt, written, ite_true] at selected
    unfold Holds
    rw [preserved_scope d term seed _ (fresh accepted.fresh selected.1),
      preserved_scope d term seed _ (fresh accepted.fresh selected.2)]
    exact holds i written equation known
  · simp only [EntryAt, written, ite_false] at selected
    obtain ⟨atResult, rightOriginal, slot, origin, variableAt, sourceAt, position⟩ := selected
    have index : d.original_count.val + slot.val = i := by omega
    unfold Holds
    rw [preserved_scope d term seed _ (fresh accepted.fresh rightOriginal)]
    have isVar : decodeScoped term equation.left = .var (d.result_scope, slot.val) := by
      simp [decodeScoped, arena.var variableAt, Term.rename, atResult]
    rw [isVar]
    simp [extend, index, known]

theorem decode_bound {V : Type} (term : Usize → Pat) (σ : Var → Term V) (root : ScopedTerm) :
    (decodeScoped term root).bind σ = (term root.term).bind (fun slot => σ (root.scope, slot)) := by
  simp [decodeScoped, Term.rename]

/-- Every referenced slot image is realized by a single result-scope
valuation extending the caller's original equation solution. -/
theorem check_generality_spec {V : Type} (nodes : Slice Node) (derivation : Derivation) (left right : ScopeImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : Images.ArenaAt nodes spell term)
    (seed : Var → Term V) (original : OriginalPremises derivation term seed) :
    check_generality nodes derivation left right ⦃ accepted => accepted = true →
      left.scope ≠ derivation.result_scope ∧ right.scope ≠ derivation.result_scope ∧
      ∃ extended : Var → Term V,
        (∀ loc, loc.1 ≠ derivation.result_scope → extended loc = seed loc) ∧
        (∀ image ∈ left.images.val, image.reason = .Slot →
          Holds term extended (ImageEquation left.scope derivation.result_scope image)) ∧
        (∀ image ∈ right.images.val, image.reason = .Slot →
          Holds term extended (ImageEquation right.scope derivation.result_scope image)) ⦄ := by
  unfold check_generality
  step with assumptions_spec nodes derivation.equations derivation.original_count derivation.result_scope left.scope right.scope
    as ⟨assumptions, checked⟩
  cases assumptions with
  | false => simp
  | true =>
    simp only [ite_true]
    let extended := extend derivation term seed
    have premises := selected_assumptions derivation left.scope right.scope arena (checked rfl) seed original
    step with Refutation.check_tape_spec nodes derivation.equations derivation.tape arena extended premises
      as ⟨tape, tapeAt⟩
    cases tape with
    | false => simp
    | true =>
      simp only [ite_true]
      step with scope_spec nodes derivation.tape derivation.result_scope left.scope left.images left.proofs as ⟨lefts, leftAt⟩
      cases lefts with
      | false => simp
      | true =>
        simp only [ite_true]
        refine WP.spec_mono (scope_spec nodes derivation.tape derivation.result_scope right.scope right.images right.proofs) ?_
        intro out rightAt yes
        have concludes (batch : ScopeImages)
            (covered : Covered derivation.tape batch.scope derivation.result_scope batch.images batch.images.val.length)
            (image : Image) (member : image ∈ batch.images.val) (slot : image.reason = .Slot) :
            Holds term extended (ImageEquation batch.scope derivation.result_scope image) := by
          obtain ⟨i, bound, recorded⟩ := List.getElem_of_mem member
          obtain ⟨j, inference, proof, selected⟩ := covered i bound image
            (List.getElem?_eq_some_iff.mpr ⟨bound, recorded⟩) slot
          rw [← selected]
          exact tapeAt rfl j (List.getElem?_eq_some_iff.mp proof).1 inference proof
        exact ⟨fresh (checked rfl).fresh (.inl rfl), fresh (checked rfl).fresh (.inr rfl),
          extended, fun loc outside => by simp [extended, extend, outside],
          concludes left (leftAt rfl), concludes right (rightAt yes)⟩

/-- One checked slot conclusion gives exactly the original variable's
value under the common result valuation. -/
theorem slot_image_factor {V : Type} (term : Usize → Pat) (seed extended : Var → Term V)
    (scope result : Usize) (image : Image) (slot : Nat)
    (kept : ∀ loc, loc.1 ≠ result → extended loc = seed loc) (separate : scope ≠ result)
    (slotAt : term image.template = .var slot)
    (checked : Holds term extended (ImageEquation scope result image)) :
    (term image.output).bind (fun i => extended (result, i)) = seed (scope, slot) := by
  unfold Holds at checked
  rw [decode_bound, decode_bound] at checked
  change (term image.template).bind (fun i => extended (scope, i)) =
    (term image.output).bind (fun i => extended (result, i)) at checked
  rw [slotAt, Term.bind_var, kept (scope, slot) separate] at checked
  exact checked.symm

end RwLogVerified.Generality
