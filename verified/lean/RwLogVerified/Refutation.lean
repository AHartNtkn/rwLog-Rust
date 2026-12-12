import RwLogVerified.Images
import RwLog.Kernel.Subterms

/-! Stock Aeneas refinement for equality proof tapes and finite-term
contradictions. Scope tokens give every original local slot its own name. -/

namespace RwLogVerified.Refutation

open Aeneas Aeneas.Std Result RwLog
open rwlog_certificate.refutation

abbrev Node := rwlog_certificate.rwlog_term.view.Node
abbrev Var := Usize × Nat
abbrev Pattern := Term Var

def decodeScoped (term : Usize → Pat) (view : ScopedTerm) : Pattern :=
  (term view.term).rename fun slot => (view.scope, slot)

def Holds {V : Type} (term : Usize → Pat) (σ : Var → Term V) (equation : Equation) : Prop :=
  (decodeScoped term equation.left).bind σ = (decodeScoped term equation.right).bind σ

def Premises {V : Type} (inputs : Slice Equation) (term : Usize → Pat) (σ : Var → Term V) : Prop :=
  ∀ equation ∈ inputs.val, Holds term σ equation

def Prefix {V : Type} (tape : Slice EqualityStep) (term : Usize → Pat) (σ : Var → Term V) (count : Nat) : Prop :=
  ∀ i < count, ∀ step, tape.val[i]? = some step → Holds term σ step.equation

private theorem slice_get {T : Type} (xs : Slice T) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) xs i = .ok xs.val[i.val]? := rfl

private theorem same_spec (a b : ScopedTerm) :
    same a b ⦃ out => out = true ↔ a = b ⦄ := by
  obtain ⟨termA, scopeA⟩ := a
  obtain ⟨termB, scopeB⟩ := b
  unfold same
  dsimp only
  split <;> simp_all

theorem same_equation_spec (a b : Equation) :
    same_equation a b ⦃ out => out = true ↔ a = b ⦄ := by
  unfold same_equation
  step with same_spec a.left b.left as ⟨sameLeft, leftEq⟩
  cases sameLeft with
  | false =>
    simp
    intro matched
    exact Bool.false_ne_true (leftEq.mpr (congrArg Equation.left matched))
  | true =>
    simp only [ite_true]
    refine WP.spec_mono (same_spec a.right b.right) ?_
    intro result rightEq
    obtain ⟨lhs, rhs⟩ := a
    obtain ⟨refL, refR⟩ := b
    change _ ↔ lhs = refL at leftEq
    simpa only [Equation.mk.injEq, leftEq.mp rfl, true_and] using rightEq

private theorem earlier_sound {V : Type} (tape : Slice EqualityStep) (term : Usize → Pat) (σ : Var → Term V)
    (index before : Usize) (checked : Prefix tape term σ before.val) :
    earlier tape index before ⦃ out => ∀ e, out = some e → Holds term σ e ⦄ := by
  simp only [earlier, ge_iff_le, slice_get, bind_ok]
  split
  · simp
  · rename_i earlierIndex
    have short : index.val < before.val := by scalar_tac
    cases found : tape.val[index.val]? with
    | none => simp
    | some proof =>
      simp only [WP.spec_ok, Option.some.injEq]
      rintro e rfl
      exact checked index.val short proof found

private theorem child_spec (nodes : Slice Node) (parent : ScopedTerm) (function : Bool) :
    child nodes parent function ⦃ out => ∀ next, out = some next →
      ∃ f x, nodes.val[parent.term.val]? = some (.App f x) ∧
        next = { parent with term := if function then f else x } ⦄ := by
  simp only [child, slice_get, bind_ok]
  cases found : nodes.val[parent.term.val]? with
  | none => simp
  | some node => cases node <;> cases function <;> simp

private theorem descent {V : Type} (nodes : Slice Node) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) (parent : ScopedTerm) {f x : Usize}
    (app : nodes.val[parent.term.val]? = some (.App f x)) :
    (decodeScoped term parent).bind σ =
      .app ((decodeScoped term { parent with term := f }).bind σ)
        ((decodeScoped term { parent with term := x }).bind σ) := by
  simp [decodeScoped, arena.app app, Term.rename, Term.bind_app]

private theorem reads_symbol {V : Type} {nodes : Slice Node} {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) (root : ScopedTerm) {symbolId : Usize}
    (read : nodes.val[root.term.val]? = some (.Sym symbolId)) :
    (decodeScoped term root).bind σ = .sym (spell symbolId) := by
  simp [decodeScoped, arena.sym read, Term.rename]

private def ChildrenAt (nodes : Slice Node) (parent equation : Equation) (function : Bool) : Prop :=
  ∃ f x g y, nodes.val[parent.left.term.val]? = some (.App f x) ∧
    nodes.val[parent.right.term.val]? = some (.App g y) ∧
    equation.left = { parent.left with term := if function then f else x } ∧
    equation.right = { parent.right with term := if function then g else y }

private theorem check_child_fields (nodes : Slice Node) (parent equation : Equation) (function : Bool) :
    check_child nodes parent equation function ⦃ out =>
      out = true → ChildrenAt nodes parent equation function ⦄ := by
  unfold check_child
  step with child_spec nodes parent.left function as ⟨lhs, gotLeft⟩
  cases lhs with
  | none => simp
  | some lhs =>
    step with child_spec nodes parent.right function as ⟨rhs, gotRight⟩
    cases rhs with
    | none => simp
    | some rhs =>
      step with same_spec lhs equation.left as ⟨agree, agreeL⟩
      cases agree with
      | false => simp
      | true =>
        simp only [ite_true]
        refine WP.spec_mono (same_spec rhs equation.right) ?_
        intro out agreeR yes
        obtain ⟨f, x, leftApp, leftChild⟩ := gotLeft lhs rfl
        obtain ⟨g, y, rightApp, rightChild⟩ := gotRight rhs rfl
        exact ⟨f, x, g, y, leftApp, rightApp,
          (agreeL.mp rfl).symm.trans leftChild, (agreeR.mp yes).symm.trans rightChild⟩

private theorem check_child_sound {V : Type} (nodes : Slice Node) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V)
    (parent equation : Equation) (function : Bool) (known : Holds term σ parent) :
    check_child nodes parent equation function ⦃ out => out = true → Holds term σ equation ⦄ := by
  apply WP.spec_mono (check_child_fields nodes parent equation function)
  intro out fields yes
  obtain ⟨f, x, g, y, leftApp, rightApp, leftEq, rightEq⟩ := fields yes
  unfold Holds at known ⊢
  rw [descent nodes arena σ _ leftApp, descent nodes arena σ _ rightApp] at known
  rw [leftEq, rightEq]
  cases function
  · exact (Term.app.inj known).2
  · exact (Term.app.inj known).1

private theorem application_sound {V : Type} (nodes : Slice Node) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) {parent function argument : Equation}
    (fnChild : ChildrenAt nodes parent function true) (argChild : ChildrenAt nodes parent argument false)
    (fnEq : Holds term σ function) (argEq : Holds term σ argument) : Holds term σ parent := by
  obtain ⟨f, x, g, y, left, right, fnLeft, fnRight⟩ := fnChild
  obtain ⟨f', x', g', y', left', right', argLeft, argRight⟩ := argChild
  obtain ⟨rfl, rfl⟩ := rwlog_certificate.rwlog_term.view.Node.App.inj (Option.some.inj (left.symm.trans left'))
  obtain ⟨rfl, rfl⟩ := rwlog_certificate.rwlog_term.view.Node.App.inj (Option.some.inj (right.symm.trans right'))
  unfold Holds at fnEq argEq ⊢
  rw [descent nodes arena σ _ left, descent nodes arena σ _ right]
  rw [fnLeft, fnRight] at fnEq
  rw [argLeft, argRight] at argEq
  exact congrArg₂ Term.app fnEq argEq

private theorem check_step_sound {V : Type} (nodes : Slice Node) (inputs : Slice Equation)
    (tape : Slice EqualityStep) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) (premises : Premises inputs term σ)
    (index : Usize) (checked : Prefix tape term σ index.val) :
    check_step nodes inputs tape index ⦃ out => out = true →
      ∀ step, tape.val[index.val]? = some step → Holds term σ step.equation ⦄ := by
  simp only [check_step, slice_get, bind_ok]
  cases observed : tape.val[index.val]? with
  | none => simp
  | some claimed =>
    simp only [Option.some.injEq]
    split
    · simp
    split
    · simp
    have entails (step : EqualityStep) (sameStep : claimed = step) (h : Holds term σ claimed.equation) :
        Holds term σ step.equation := sameStep ▸ h
    cases claimed.reason with
    | Input source =>
      cases found : inputs.val[source.val]? with
      | none => simp [found]
      | some expected =>
        simp only [found]
        refine WP.spec_mono (same_equation_spec _ _) ?_
        intro out proof yes step matched
        exact entails step matched ((proof.mp yes).symm ▸ premises _ (List.mem_of_getElem? found))
    | Symmetry proof =>
      step with earlier_sound tape term σ proof index checked as ⟨entry, proved⟩
      cases entry with
      | none => simp
      | some entry =>
        step with same_spec claimed.equation.left entry.right as ⟨lhs, leftEq⟩
        cases lhs with
        | false => simp
        | true =>
          simp only [ite_true]
          refine WP.spec_mono (same_spec claimed.equation.right entry.left) ?_
          intro out rightEq yes step matched
          apply entails step matched
          unfold Holds
          rw [leftEq.mp rfl, rightEq.mp yes]
          exact (proved _ rfl).symm
    | Transitivity first second =>
      step with earlier_sound tape term σ first index checked as ⟨one, provedOne⟩
      cases one with
      | none => simp
      | some one =>
        step with earlier_sound tape term σ second index checked as ⟨two, provedTwo⟩
        cases two with
        | none => simp
        | some two =>
          step with same_spec claimed.equation.left one.left as ⟨lhs, leftEq⟩
          cases lhs with
          | false => simp
          | true =>
            simp only [ite_true]
            step with same_spec one.right two.left as ⟨middle, middleEq⟩
            cases middle with
            | false => simp
            | true =>
              simp only [ite_true]
              refine WP.spec_mono (same_spec claimed.equation.right two.right) ?_
              intro out rightEq yes step matched
              apply entails step matched
              have h₁ := provedOne _ rfl
              have h₂ := provedTwo _ rfl
              unfold Holds at h₁ h₂ ⊢
              rw [leftEq.mp rfl, rightEq.mp yes]
              rw [middleEq.mp rfl] at h₁
              exact h₁.trans h₂
    | Function proof | Argument proof =>
      step with earlier_sound tape term σ proof index checked as ⟨entry, proved⟩
      cases entry with
      | none => simp
      | some entry =>
        exact WP.spec_mono (check_child_sound nodes arena σ _ _ _ (proved _ rfl))
          (fun _ related yes step matched => entails step matched (related yes))

    | Reflexivity =>
      refine WP.spec_mono (same_spec _ _) ?_
      intro out proof yes step matched
      apply entails step matched
      unfold Holds
      rw [proof.mp yes]
    | Symbol =>
      cases left : nodes.val[claimed.equation.left.term.val]? <;>
        cases right : nodes.val[claimed.equation.right.term.val]? <;> simp
      rename_i lhs rhs
      cases lhs <;> cases rhs <;> simp
      case Sym.Sym f g =>
        intro matched
        unfold Holds
        rw [reads_symbol arena σ _ left, reads_symbol arena σ _ right, matched]
    | Application function argument =>
      step with earlier_sound tape term σ function index checked as ⟨fn, provedFn⟩
      cases fn with
      | none => simp
      | some fn =>
        step with earlier_sound tape term σ argument index checked as ⟨arg, provedArg⟩
        cases arg with
        | none => simp
        | some arg =>
          step with check_child_fields nodes claimed.equation fn true as ⟨coveredFn, fnFields⟩
          cases coveredFn with
          | false => simp
          | true =>
            simp only [ite_true]
            refine WP.spec_mono (check_child_fields nodes claimed.equation arg false) ?_
            intro out argFields yes step matched
            exact entails step matched (application_sound nodes arena σ (fnFields rfl) (argFields yes)
              (provedFn _ rfl) (provedArg _ rfl))

/-- Each accepted equality step follows from the exact input equation
slice under every assignment, including when premises have separate scopes. -/
theorem check_tape_spec {V : Type} (nodes : Slice Node) (inputs : Slice Equation)
    (tape : Slice EqualityStep) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) (premises : Premises inputs term σ) :
    check_tape nodes inputs tape ⦃ out => out = true → Prefix tape term σ tape.val.length ⦄ := by
  unfold check_tape check_tape_loop
  apply loop.spec_decr_nat (fun i : Usize => tape.val.length - i.val)
    (fun i => i.val ≤ tape.val.length ∧ Prefix tape term σ i.val)
  · intro i ⟨bound, checked⟩
    unfold check_tape_loop.body
    dsimp only
    split
    · have inside : i.val < tape.val.length := by scalar_tac
      step with check_step_sound nodes inputs tape arena σ premises i checked as ⟨out, next⟩
      cases out with
      | false => simp
      | true =>
        simp only [ite_true]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j strict proof observed
        by_cases short : j < i.val
        · exact checked j short proof observed
        · have equal : j = i.val := by omega
          subst j
          exact next rfl proof observed
    · have done : i.val = tape.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun _ j hj => checked j (done ▸ hj))
  · simp [Prefix]

private theorem clash_rejects {V : Type} (nodes : Slice Node) (inputs : Slice Equation)
    (tape : Slice EqualityStep) (conclusion : Usize) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (spellDistinct : Function.Injective spell)
    (σ : Var → Term V) (premises : Premises inputs term σ) :
    check_clash nodes inputs tape conclusion ⦃ out => out = false ⦄ := by
  unfold check_clash
  step with check_tape_spec nodes inputs tape arena σ premises as ⟨accepted, checked⟩
  cases accepted with
  | false => simp
  | true =>
    simp only [ite_true, slice_get, bind_ok]
    cases member : tape.val[conclusion.val]? with
    | none => simp
    | some proof =>
      have holds := checked rfl conclusion.val (List.getElem?_eq_some_iff.mp member).1 proof member
      unfold Holds at holds
      cases left : nodes.val[proof.equation.left.term.val]? <;> cases right : nodes.val[proof.equation.right.term.val]? <;>
        simp [left, right]
      rename_i lhs rhs
      cases lhs <;> cases rhs <;> simp
      case Sym.Sym f g =>
        rw [reads_symbol arena σ _ left, reads_symbol arena σ _ right] at holds
        have equality := spellDistinct (Term.sym.inj holds)
        simp [equality]
      case Sym.App f g x =>
        rw [reads_symbol arena σ _ left, descent nodes arena σ _ right] at holds
        cases holds
      case App.Sym f x g =>
        rw [descent nodes arena σ _ left, reads_symbol arena σ _ right] at holds
        cases holds

/-- A stock-extracted rigid contradiction excludes all finite-term
assignments satisfying the exact input equations. -/
theorem check_clash_sound {V : Type} (nodes : Slice Node) (inputs : Slice Equation)
    (tape : Slice EqualityStep) (conclusion : Usize) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (spellDistinct : Function.Injective spell)
    (accepted : check_clash nodes inputs tape conclusion = .ok true) :
    ¬ ∃ σ : Var → Term V, Premises inputs term σ := by
  rintro ⟨σ, premises⟩
  have impossible := clash_rejects nodes inputs tape conclusion arena spellDistinct σ premises
  rw [accepted, WP.spec_ok] at impossible
  cases impossible

private def depth {V : Type} (term : Usize → Pat) (σ : Var → Term V) (root : ScopedTerm) : Nat :=
  ((decodeScoped term root).bind σ).height

private theorem edge_descent {V : Type} (nodes : Slice Node) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) {parent next : ScopedTerm}
    (function : Bool)
    (edge : ∃ f x, nodes.val[parent.term.val]? = some (.App f x) ∧
      next = { parent with term := if function then f else x }) :
    depth term σ next < depth term σ parent := by
  obtain ⟨f, x, app, rfl⟩ := edge
  unfold depth
  rw [descent nodes arena σ _ app]
  cases function
  · exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
  · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

private def LinkAt {V : Type} (term : Usize → Pat) (σ : Var → Term V) (current next : ScopedTerm) :
    Option Bool → Prop
  | none => True
  | some false => depth term σ next = depth term σ current
  | some true => depth term σ next < depth term σ current

private theorem link_sound {V : Type} (nodes : Slice Node) (tape : Slice EqualityStep)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : Images.ArenaAt nodes spell term)
    (σ : Var → Term V) (checked : Prefix tape term σ tape.val.length)
    (current : ScopedTerm) (link : Link) :
    check_link nodes tape current link ⦃ LinkAt term σ current link.next ⦄ := by
  simp only [check_link, slice_get, bind_ok]
  cases link.movement with
  | Equal proof =>
    cases found : tape.val[proof.val]? with
    | none => simp [found, LinkAt]
    | some step =>
      simp only [found]
      step with same_spec current step.equation.left as ⟨left, l⟩
      cases left with
      | false => simp [LinkAt]
      | true =>
        simp only [ite_true]
        step with same_spec link.next step.equation.right as ⟨right, r⟩
        cases right with
        | false => simp [LinkAt]
        | true =>
          simp
          have held := checked proof.val (List.getElem?_eq_some_iff.mp found).1 step found
          unfold LinkAt depth
          rw [l.mp rfl, r.mp rfl]
          exact congrArg Term.height held.symm
  | Function | Argument =>
    step with child_spec nodes current _ as ⟨expected, child⟩
    cases expected with
    | none => simp [LinkAt]
    | some expected =>
      step with same_spec expected link.next as ⟨agree, equal⟩
      cases agree with
      | false => simp [LinkAt]
      | true =>
        simp
        first
        | exact edge_descent nodes arena σ true (equal.mp rfl ▸ child expected rfl)
        | exact edge_descent nodes arena σ false (equal.mp rfl ▸ child expected rfl)

private theorem occurs_loop_rejects {V : Type} (nodes : Slice Node) (tape : Slice EqualityStep)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : Images.ArenaAt nodes spell term)
    (σ : Var → Term V) (checked : Prefix tape term σ tape.val.length)
    (root : ScopedTerm) (path : Slice Link) :
    check_occurs_loop nodes tape root.term root.scope path 0#usize root false ⦃ out => out = false ⦄ := by
  unfold check_occurs_loop
  apply loop.spec_decr_nat (fun (i, _, _) => path.val.length - i.val)
    (fun (i, current, descended) =>
      i.val ≤ path.val.length ∧ depth term σ current ≤ depth term σ root ∧
        (descended = true → depth term σ current < depth term σ root))
  · rintro ⟨i, current, descended⟩ ⟨bounded, leRoot, ltRoot⟩
    unfold check_occurs_loop.body
    dsimp only
    split
    · have inside : i.val < path.val.length := by scalar_tac
      simp only [slice_get, bind_ok]
      cases found : path.val[i.val]? with
      | none => simp
      | some link =>
        step with link_sound nodes tape arena σ checked current link as ⟨out, moved⟩
        cases out with
        | none => simp
        | some proper =>
          cases descended <;> cases proper <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
          all_goals
            step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
          all_goals
            dsimp only [LinkAt] at moved
            refine ⟨by omega, by omega, ?_, by omega⟩
            intro wasProper
            first | exact (Bool.false_ne_true wasProper).elim | omega | have := ltRoot rfl; omega
    · cases descended with
      | false => simp
      | true =>
        simp only [ite_true]
        step with same_spec current { term := root.term, scope := root.scope } as ⟨sameRoot, equal⟩
        cases sameRoot with
        | false => simp
        | true =>
          have identical : current = root := equal.mp rfl
          exact (Nat.lt_irrefl _ (identical ▸ ltRoot rfl)).elim
  · simp

private theorem occurs_rejects {V : Type} (nodes : Slice Node) (inputs : Slice Equation)
    (tape : Slice EqualityStep) (root : ScopedTerm) (path : Slice Link) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term) (σ : Var → Term V) (premises : Premises inputs term σ) :
    check_occurs nodes inputs tape root path ⦃ out => out = false ⦄ := by
  unfold check_occurs
  step with check_tape_spec nodes inputs tape arena σ premises as ⟨accepted, checked⟩
  cases accepted with
  | false => simp
  | true =>
    simp only [ite_true, slice_get, bind_ok]
    cases read : nodes.val[root.term.val]? with
    | none => simp
    | some node =>
      cases node with
      | Var _ => exact occurs_loop_rejects nodes tape arena σ (checked rfl) root path
      | Sym _ | App _ _ => simp

/-- A stock-extracted proper occurrence cycle excludes every finite-term
assignment, including cycles witnessed through equations between scopes. -/
theorem check_occurs_sound {V : Type} (nodes : Slice Node) (inputs : Slice Equation)
    (tape : Slice EqualityStep) (root : ScopedTerm) (path : Slice Link) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : Images.ArenaAt nodes spell term)
    (accepted : check_occurs nodes inputs tape root path = .ok true) :
    ¬ ∃ σ : Var → Term V, Premises inputs term σ := by
  rintro ⟨σ, premises⟩
  have impossible := occurs_rejects nodes inputs tape root path arena σ premises
  rw [accepted, WP.spec_ok] at impossible
  cases impossible

end RwLogVerified.Refutation
