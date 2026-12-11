import RwLogVerified.Productivity
import Init.Data.List.Nat.Count

/-!
# Total productivity inference

The Rust generator scans a fixed definition table in index order. The count
of true flags grows after each changed pass. An unchanged pass validates all
equations, and exhausting the pass budget implies that every flag is true.
Each promotion is forced by the equations, so the output is least on the
represented names.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core alloc.vec RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem initial_flags_loop_spec (count : Usize) (initial : Vec Bool) (index : Usize)
    (hbound : index.val ≤ count.val) (hprefix : initial.val = List.replicate index.val false) :
    productivity_infer.initial_flags_loop count initial index ⦃ out =>
      out.val = List.replicate count.val false ⦄ := by
  unfold productivity_infer.initial_flags_loop
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Usize => count.val - state.2.val)
    (fun state => state.2.val ≤ count.val ∧ state.1.val = List.replicate state.2.val false)
  · rintro ⟨seen, nextIndex⟩ ⟨hbound, hprefix⟩
    unfold productivity_infer.initial_flags_loop.body
    dsimp only at hbound hprefix ⊢
    split
    · rename_i hlt
      have hlt' : nextIndex.val < count.val := hlt
      have hlen : seen.val.length < Usize.max := by
        simpa [hprefix] using (show nextIndex.val < Usize.max by scalar_tac)
      step with Vec.push_spec seen false hlen as ⟨more, hmore⟩
      step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac)
        as ⟨after, hafter⟩
      have hi : after.val = nextIndex.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hmore, hprefix, hi, List.replicate_add]
      rfl
    · rename_i hge
      rw [WP.spec_ok]
      have he : nextIndex.val = count.val := by scalar_tac
      simpa only [he] using hprefix
  · exact ⟨hbound, hprefix⟩

private theorem initial_flags_spec (count : Usize) :
    productivity_infer.initial_flags count ⦃ out =>
      out.val = List.replicate count.val false ⦄ := by
  unfold productivity_infer.initial_flags
  exact initial_flags_loop_spec count (Vec.new Bool) 0#usize (by simp) rfl

/-- Number of promoted flags. -/
private def flagCount (flags : Slice Bool) : Nat := flags.val.countP id

/-- A prefix of the table satisfies all equations under the current flags. -/
private def PrefixUpper (names : Nat → Name) (P : Program) (flags : Slice Bool) (stop : Nat) :
    Prop :=
  ∀ i, i < stop →
    Productivity.possible (liftFlags names flags) (P.body (names i)) = true →
    indexedFlag flags i = true

private theorem prefixUpper_step {P : Program} {flags : Slice Bool} {i : Nat}
    (closedPrefix : PrefixUpper names P flags i)
    (head : Productivity.possible (liftFlags names flags) (P.body (names i)) = true →
      indexedFlag flags i = true) : PrefixUpper names P flags (i + 1) := by
  intro j hj hp
  by_cases hlt : j < i
  · exact closedPrefix j hlt hp
  · have he : j = i := by omega
    subst j
    exact head hp

/-- Every promoted index must also be true under any semantic upper assignment. -/
private def BelowUpper (names : Nat → Name) (P : Program) (flags : Slice Bool) : Prop :=
  ∀ candidate, Productivity.Upper P candidate →
    ∀ i, indexedFlag flags i = true → candidate (names i) = true

private theorem possible_mono_on_expr {s : store.Store} {e : eval.Expr} {q : Rel}
    {f g : Name → Bool} (h : ∀ i, f (names i) = true → g (names i) = true)
    (hq : ExprAt nm names s e q) :
    Productivity.possible f q = true → Productivity.possible g q = true := by
  induction hq with
  | zero | span _ => exact id
  | or _ _ ha hb => simpa only [Productivity.possible, Bool.or_eq_true] using Or.imp ha hb
  | seq _ _ ha hb | and _ _ ha hb =>
    simpa only [Productivity.possible, Bool.and_eq_true] using And.imp ha hb
  | conv _ ha => exact ha
  | call i => exact h i.val

private theorem promote_below_upper {s : store.Store} {e : eval.Expr} {P : Program}
    {flags : Slice Bool} {i : Usize}
    (hnames : Function.Injective names) (hbelow : BelowUpper names P flags)
    (he : ExprAt nm names s e (P.body (names i.val)))
    (hpossible : Productivity.possible (liftFlags names flags) (P.body (names i.val)) = true) :
    BelowUpper names P (flags.set i true) := by
  intro candidate hupper j hj
  by_cases hj' : i.val = j
  · subst j
    apply hupper
    refine possible_mono_on_expr (fun k hk => hbelow candidate hupper k ?_) he hpossible
    exact (liftFlags_at hnames flags k).symm.trans hk
  · apply hbelow candidate hupper j
    simpa only [indexedFlag, Slice.set_val_eq, List.getElem?_set_ne hj'] using hj

/-- During a pass, either at least one flag has changed, or the processed
prefix is already closed under the current assignment. -/
private def PassInvariant (names : Nat → Name) (P : Program) (size initialCount : Nat)
    (state : Slice Bool × Bool × Usize) : Prop :=
  state.2.2.val ≤ size ∧ state.1.val.length = size ∧
  initialCount + (if state.2.1 then 1 else 0) ≤ flagCount state.1 ∧
  (state.2.1 = false → PrefixUpper names P state.1 state.2.2.val) ∧
  BelowUpper names P state.1

private theorem promote_pass_loop_spec {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P)
    (initialCount : Nat) (flags : Slice Bool) (changed : Bool) (index : Usize)
    (hinv : PassInvariant names P defs.val.length initialCount (flags, changed, index)) :
    productivity_infer.promote_pass_loop defs flags changed index ⦃ out =>
      out.2.val.length = defs.val.length ∧
      initialCount + (if out.1 then 1 else 0) ≤ flagCount out.2 ∧
      (out.1 = false → Productivity.Upper P (liftFlags names out.2)) ∧
      BelowUpper names P out.2 ⦄ := by
  unfold productivity_infer.promote_pass_loop
  apply loop.spec_decr_nat
    (fun state : Slice Bool × Bool × Usize => defs.val.length - state.2.2.val)
    (PassInvariant names P defs.val.length initialCount)
  · rintro ⟨seen, changed, nextIndex⟩ hseen
    obtain ⟨hbound, hsize, hgrowth, hprefix, hbelow⟩ := hseen
    unfold productivity_infer.promote_pass_loop.body
    dsimp only at hbound hsize hgrowth hprefix ⊢
    split
    · rename_i hlt
      have hi : nextIndex.val < defs.val.length := by scalar_tac
      have hfi : nextIndex.val < seen.val.length := by omega
      step with Slice.index_usize_spec seen nextIndex hfi as ⟨bit, hbit⟩
      cases bit with
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac)
          as ⟨after, hafter⟩
        have hcursor : after.val = nextIndex.val + 1 := by scalar_tac
        have hflag : indexedFlag seen nextIndex.val = true := (indexedFlag_get hfi).trans hbit.symm
        refine ⟨⟨by dsimp only; omega, hsize, hgrowth, ?_, hbelow⟩, by omega⟩
        intro hc
        rw [hcursor]
        exact prefixUpper_step (hprefix hc) (fun _ => hflag)
      | false =>
        rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
        have hx := hP nextIndex.val
        rw [List.getElem?_eq_getElem hi] at hx
        step with Slice.index_usize_spec defs nextIndex hi as ⟨body, he⟩
        subst body
        step with possible_refines hnames seen hx as ⟨may, hmay⟩
        cases may with
        | true =>
          rw [ite_eq_left (rfl : (true : Bool) = true)]
          step with Slice.update_spec seen nextIndex true hfi as ⟨more, hmore⟩
          step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac)
            as ⟨after, hafter⟩
          have hcursor : after.val = nextIndex.val + 1 := by scalar_tac
          have hcount : flagCount more = flagCount seen + 1 := by
            unfold flagCount
            rw [hmore, Slice.set_val_eq, List.countP_set hfi]
            simp [← hbit]
          have hstart : initialCount ≤ flagCount seen := by omega
          refine ⟨⟨by dsimp only; omega, ?_, ?_, by simp, ?_⟩, by omega⟩
          · simpa [hmore] using hsize
          · change initialCount + 1 ≤ flagCount more
            omega
          · exact hmore ▸ promote_below_upper hnames hbelow hx hmay.symm
        | false =>
          rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
          step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac)
            as ⟨after, hafter⟩
          have hcursor : after.val = nextIndex.val + 1 := by scalar_tac
          refine ⟨⟨by dsimp only; omega, hsize, hgrowth, ?_, hbelow⟩, by omega⟩
          intro hc
          rw [hcursor]
          exact prefixUpper_step (hprefix hc) (by simp [← hmay])
    · rename_i hge
      rw [WP.spec_ok]
      refine ⟨hsize, hgrowth, ?_, hbelow⟩
      intro hunchanged
      apply upper_of_suffix hnames hP
      intro i _ hi hp
      have he : nextIndex.val = defs.val.length := by scalar_tac
      exact hprefix hunchanged i (by omega) hp
  · exact hinv

private theorem promote_pass_spec {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P)
    (flags : Slice Bool) (hlen : flags.val.length = defs.val.length)
    (hbelow : BelowUpper names P flags) :
    productivity_infer.promote_pass defs flags ⦃ out =>
      out.2.val.length = defs.val.length ∧
      flagCount flags + (if out.1 then 1 else 0) ≤ flagCount out.2 ∧
      (out.1 = false → Productivity.Upper P (liftFlags names out.2)) ∧
      BelowUpper names P out.2 ⦄ := by
  unfold productivity_infer.promote_pass
  apply promote_pass_loop_spec hnames hP (flagCount flags)
  refine ⟨by scalar_tac, hlen, by simp, ?_, hbelow⟩
  intro _ i hi
  simp at hi

private theorem upper_of_all_true {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P) (flags : Slice Bool)
    (hlen : flags.val.length = defs.val.length) (hcount : defs.val.length ≤ flagCount flags) :
    Productivity.Upper P (liftFlags names flags) := by
  apply upper_of_suffix hnames hP
  intro i _ hi _
  have h : flagCount flags = flags.val.length :=
    Nat.le_antisymm List.countP_le_length (by simpa [hlen] using hcount)
  have hh := List.countP_eq_length.mp h
  have hib : i < flags.val.length := by omega
  rw [indexedFlag_get hib]
  exact hh _ (List.getElem_mem hib)

private theorem infer_loop_spec {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P)
    (flags : Vec Bool) (remaining : Usize)
    (hlen : flags.val.length = defs.val.length)
    (hbudget : defs.val.length ≤ flagCount flags.slice + remaining.val)
    (hbelow : BelowUpper names P flags.slice) :
    productivity_infer.infer_loop defs flags remaining ⦃ out =>
      out.val.length = defs.val.length ∧ Productivity.Upper P (liftFlags names out.slice) ∧
      BelowUpper names P out.slice ⦄ := by
  unfold productivity_infer.infer_loop
  apply loop.spec_decr_nat (fun state : Vec Bool × Usize => state.2.val)
    (fun state => state.1.val.length = defs.val.length ∧
      defs.val.length ≤ flagCount state.1.slice + state.2.val ∧ BelowUpper names P state.1.slice)
  · rintro ⟨seen, todo⟩ ⟨hsize, hbudget, hbelow⟩
    unfold productivity_infer.infer_loop.body
    dsimp only at hsize hbudget ⊢
    split
    · rename_i htodo
      have ht : 0 < todo.val := by scalar_tac
      simp only [Vec.deref_mut, lift]
      step with promote_pass_spec hnames hP seen.slice hsize hbelow
        as ⟨changed, more, hlen, hgain, hclosed, hleast⟩
      cases changed with
      | false =>
        rw [ite_eq_right (show (false : Bool) ≠ true by decide), WP.spec_ok]
        exact ⟨hlen, hclosed rfl, hleast⟩
      | true =>
        rw [ite_eq_left (rfl : (true : Bool) = true)]
        step with Usize.sub_spec (x := todo) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = todo.val - 1 := by scalar_tac
        refine ⟨hlen, ?_, hleast, by omega⟩
        have hg : flagCount seen.slice + 1 ≤ flagCount more := hgain
        omega
    · rename_i hz
      have hzero : todo.val = 0 := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hsize, upper_of_all_true hnames hP seen.slice hsize (by omega), hbelow⟩
  · exact ⟨hlen, hbudget, hbelow⟩

/-- Rust inference computes the least semantic upper assignment on the
indexed names. The lift assigns true to unrepresented names. -/
theorem infer_productivity_least_spec {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P) :
    productivity_infer.infer defs ⦃ out =>
      out.val.length = defs.val.length ∧ Productivity.Upper P (liftFlags names out.slice) ∧
      ∀ candidate, Productivity.Upper P candidate →
        ∀ i, indexedFlag out.slice i = true → candidate (names i) = true ⦄ := by
  unfold productivity_infer.infer
  step with initial_flags_spec defs.len as ⟨flags, hflags⟩
  have hlen : flags.val.length = defs.val.length := by simp [hflags]
  refine infer_loop_spec hnames hP flags defs.len hlen (by scalar_tac) ?_
  intro _ _ i hi
  have hf : indexedFlag flags.slice i = false := by
    change (flags.val[i]?).getD false = false
    rw [hflags, List.getElem?_replicate]
    split <;> rfl
  rw [hf] at hi
  contradiction

/-- Rust inference terminates and returns a flag for each definition. The
returned flags are a sound upper assignment for the represented program. -/
theorem infer_productivity_spec {s : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hnames : Function.Injective names) (hP : ProgramAt nm names s defs P) :
    productivity_infer.infer defs ⦃ out =>
      out.val.length = defs.val.length ∧ Productivity.Upper P (liftFlags names out.slice) ⦄ := by
  refine WP.spec_mono (infer_productivity_least_spec hnames hP) ?_
  rintro _ ⟨hlen, hupper, _⟩
  exact ⟨hlen, hupper⟩

end RwLogVerified
