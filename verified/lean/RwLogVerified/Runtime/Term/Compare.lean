import RwLogVerified.Runtime.Term.Occurs

/-! Exact decisions of the extracted two-head comparison. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

variable {M : Type} (impl : unify.OccursMemo M)
open RwLog (Pat)

inductive Compared (nodes : Slice Node) (symbol : Nat → Sym) (before : KernelState M) (θ : Nat → Pat)
    (a b : Pat) : Phase → KernelState M → Prop where
  | equal (same : a = b) : Compared nodes symbol before θ a b .Pending before
  | assign {target : Usize} {rhs : View} {t : Pat} {scratch : alloc.vec.Vec ScanFrame}
      (term : TermAt nodes symbol before.bindings.val.length rhs t)
      (orientation : (a = .var target.val ∧ b = t) ∨ (b = .var target.val ∧ a = t))
      (inside : target.val < before.bindings.val.length) (unused : slot before.bindings.val target.val = none)
      (nontrivial : t.bind θ ≠ .var target.val) (single : scratch.val = [.Visit rhs]) :
      Compared nodes symbol before θ a b (.Occurs target rhs) { before with occurs := scratch }
  | decompose {l r u v : View} {la lb ra rb : Pat} {pending : alloc.vec.Vec (View × View)}
      (shapeA : a = .app la lb) (shapeB : b = .app ra rb)
      (termL : TermAt nodes symbol before.bindings.val.length l la)
      (termR : TermAt nodes symbol before.bindings.val.length r lb)
      (termU : TermAt nodes symbol before.bindings.val.length u ra)
      (termV : TermAt nodes symbol before.bindings.val.length v rb)
      (placed : pending.val = before.pending.val ++ [(r, v), (l, u)]) :
      Compared nodes symbol before θ a b .Pending { before with pending := pending }
  | conflict (impossible : ∀ {W : Type} (σ : Nat → RwLog.Term W), a.bind σ ≠ b.bind σ) :
      Compared nodes symbol before θ a b (.Done .NoSolution) before

private theorem free_slot {nodes : Slice Node} {bindings : Slice (Option View)} {v : View} {x : Usize}
    (known : Ready nodes bindings v (.Var x)) : x.val < bindings.val.length ∧ slot bindings.val x.val = none := by
  obtain ⟨⟨_, _, _, inside⟩, unused⟩ := known
  exact ⟨inside, by simp [slot, show bindings.val[x.val]? = some none from unused]⟩

private theorem variable_pattern {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v : View} {x : Usize} {a : Pat} (known : Ready nodes bindings v (.Var x))
    (read : TermAt nodes symbol bindings.val.length v a) : a = .var x.val :=
  term_unique read (.var known.1)

private theorem symbol_pattern {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v : View} {x : Usize} {a : Pat} (known : Ready nodes bindings v (.Sym x))
    (read : TermAt nodes symbol bindings.val.length v a) : a = .sym (symbol x.val) :=
  term_unique read (.sym known.1)

private theorem app_pattern {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v l r : View} {t : Pat} (known : Ready nodes bindings v (.App l r))
    (read : TermAt nodes symbol bindings.val.length v t) :
    ∃ a b, t = .app a b ∧ TermAt nodes symbol bindings.val.length l a ∧ TermAt nodes symbol bindings.val.length r b := by
  obtain ⟨a, b, ha, hb⟩ := app_parts known.1 ⟨t, read⟩
  exact ⟨a, b, term_unique read (.app known.1 ha hb), ha, hb⟩

theorem compare_spec (nodes : Slice Node) (symbol : Nat → Sym) (injective : Function.Injective symbol)
    (before : KernelState M) (θ : Nat → Pat) (left right : View) (headL headR : Head) (a b : Pat)
    (model : Model nodes symbol before.bindings.val.length before.bindings.val θ)
    (readyL : Ready nodes before.bindings.deref left headL) (readyR : Ready nodes before.bindings.deref right headR)
    (termL : TermAt nodes symbol before.bindings.val.length left a)
    (termR : TermAt nodes symbol before.bindings.val.length right b)
    (empty : before.occurs.val = []) (room : before.pending.val.length + 2 ≤ Usize.max) :
    unify.Unification.compare impl before left headL right headR ⦃ phase after => Compared nodes symbol before θ a b phase after ⦄ := by
  have readL : TermAt nodes symbol before.bindings.deref.val.length left a := by simpa only [deref_list]
  have readR : TermAt nodes symbol before.bindings.deref.val.length right b := by simpa only [deref_list]
  have scratchRoom : before.occurs.val.length < Usize.max := by rw [empty]; scalar_tac
  have bindLeft (x : Usize) (root : Ready nodes before.bindings.deref left (.Var x))
      (different : b.bind θ ≠ .var x.val) (scratch : alloc.vec.Vec ScanFrame)
      (pushed : scratch.val = before.occurs.val ++ [.Visit right]) :
      Compared nodes symbol before θ a b (.Occurs x right) { before with occurs := scratch } := by
    obtain ⟨inside, unused⟩ := free_slot root
    exact .assign termR (.inl ⟨variable_pattern root readL, rfl⟩)
      (by simpa only [deref_list] using inside) (by simpa only [deref_list] using unused) different
      (by simpa only [empty, List.nil_append] using pushed)
  have bindRight (y : Usize) (root : Ready nodes before.bindings.deref right (.Var y))
      (different : a.bind θ ≠ .var y.val) (scratch : alloc.vec.Vec ScanFrame)
      (pushed : scratch.val = before.occurs.val ++ [.Visit left]) :
      Compared nodes symbol before θ a b (.Occurs y left) { before with occurs := scratch } := by
    obtain ⟨inside, unused⟩ := free_slot root
    exact .assign termL (.inr ⟨variable_pattern root readR, rfl⟩)
      (by simpa only [deref_list] using inside) (by simpa only [deref_list] using unused) different
      (by simpa only [empty, List.nil_append] using pushed)
  rw [unify.Unification.compare.eq_def, ← ite_and]
  split
  · rename_i equal
    have same : left = right := view_eq equal.1 equal.2
    apply (WP.spec_ok _).mpr
    exact .equal (term_unique termL (by rw [same]; exact termR))
  · cases headL with
    | Var x =>
      cases headR with
      | Var y =>
        dsimp only
        split
        · rename_i same
          apply (WP.spec_ok _).mpr
          exact .equal ((variable_pattern readyL readL).trans (same ▸ (variable_pattern readyR readR).symm))
        · rename_i different
          have variableY := variable_pattern readyR readR
          have unused : slot before.bindings.val y.val = none := by simpa only [deref_list] using (free_slot readyR).2
          have nontrivial : b.bind θ ≠ .var x.val := by
            rw [variableY, RwLog.Term.bind_var, model.identity y.val unused]
            exact fun equality => different (UScalar.eq_of_val_eq (RwLog.Term.var.inj equality).symm)
          step with alloc.vec.Vec.push_spec before.occurs (.Visit right) scratchRoom as ⟨stack, stored⟩
          exact bindLeft x readyL nontrivial stack stored
      | Sym y =>
        step with alloc.vec.Vec.push_spec before.occurs (.Visit right) scratchRoom as ⟨stack, stored⟩
        exact bindLeft x readyL (by rw [symbol_pattern readyR readR]; simp) stack stored
      | App u v =>
        obtain ⟨c, d, shape, _, _⟩ := app_pattern readyR readR
        step with alloc.vec.Vec.push_spec before.occurs (.Visit right) scratchRoom as ⟨stack, stored⟩
        exact bindLeft x readyL (by rw [shape]; simp) stack stored
    | Sym x =>
      have shapeL := symbol_pattern readyL readL
      cases headR with
      | Var y =>
        step with alloc.vec.Vec.push_spec before.occurs (.Visit left) scratchRoom as ⟨stack, stored⟩
        exact bindRight y readyR (by rw [shapeL]; simp) stack stored
      | Sym y =>
        have shapeR := symbol_pattern readyR readR
        dsimp only
        split
        · rename_i same
          exact (WP.spec_ok _).mpr (.equal (shapeL.trans (same ▸ shapeR.symm)))
        · rename_i distinct
          apply (WP.spec_ok _).mpr
          apply Compared.conflict
          intro W σ equal
          rw [shapeL, shapeR] at equal
          exact distinct (UScalar.eq_of_val_eq (injective (RwLog.Term.sym.inj equal)))
      | App u v =>
        obtain ⟨c, d, shapeR, _, _⟩ := app_pattern readyR readR
        exact (WP.spec_ok _).mpr (.conflict (by intro W σ; rw [shapeL, shapeR]; simp))
    | App l r =>
      obtain ⟨a₁, a₂, shapeL, firstL, secondL⟩ := app_pattern readyL readL
      cases headR with
      | Var y =>
        step with alloc.vec.Vec.push_spec before.occurs (.Visit left) scratchRoom as ⟨stack, stored⟩
        exact bindRight y readyR (by rw [shapeL]; simp) stack stored
      | Sym y =>
        have shapeR := symbol_pattern readyR readR
        exact (WP.spec_ok _).mpr (.conflict (by intro W σ; rw [shapeL, shapeR]; simp))
      | App u v =>
        obtain ⟨b₁, b₂, shapeR, firstR, secondR⟩ := app_pattern readyR readR
        step with alloc.vec.Vec.push_spec before.pending (r, v) (by scalar_tac) as ⟨first, pushedFirst⟩
        step with alloc.vec.Vec.push_spec first (l, u) (by scalar_tac) as ⟨pending, pushedSecond⟩
        exact .decompose shapeL shapeR
          (by simpa only [deref_list] using firstL) (by simpa only [deref_list] using secondL)
          (by simpa only [deref_list] using firstR) (by simpa only [deref_list] using secondR)
          (by rw [pushedSecond, pushedFirst, List.append_assoc]; rfl)

end RwLogVerified.Runtime.Term
