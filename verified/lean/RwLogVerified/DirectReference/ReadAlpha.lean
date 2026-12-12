import RwLogVerified.DirectReference.ReadScope

/-! Prefix-stable dense renaming and output interpretation for the protected
term reifier. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View TermAt)

def NamesKept (before after : List Usize) : Prop :=
  ∀ i : Nat, ∀ rawName, before[i]? = some rawName → after[i]? = some rawName

theorem Keeps.refl (nodes : Slice Node) : Keeps nodes nodes := fun _ _ read => read

theorem Keeps.trans {before middle after : Slice Node} (first : Keeps before middle) (second : Keeps middle after) :
    Keeps before after := fun i node read => second i node (first i node read)

theorem NamesKept.refl (names : List Usize) : NamesKept names names := fun _ _ read => read

theorem names_append (names : List Usize) (slot : Usize) : NamesKept names (names ++ [slot]) := by
  intro i rawName read
  rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp read).1)]
  exact read

theorem keeps_append {before after : Slice Node} {node : Node} (append : after.val = before.val ++ [node]) :
    Keeps before after := by
  intro i n read
  rw [append, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp read).1)]
  exact read

theorem read_prefix_length {α : Type} {before after : List α}
    (kept : ∀ i : Nat, ∀ v, before[i]? = some v → after[i]? = some v) : before.length ≤ after.length := by
  by_contra! shorter
  have absent : after[after.length]? = none := List.getElem?_eq_none (Nat.le_refl _)
  rw [kept _ _ (List.getElem?_eq_getElem shorter)] at absent
  contradiction

def alpha (names : List Usize) (dense : Nat) : Pat :=
  .var ((names[dense]?.getD 0#usize).val)

def OutputAt (spell : Nat → Sym) (nodes : Slice Node) (names : List Usize) (id : Usize) (p : Pat) : Prop :=
  ∃ dense, TermAt nodes spell names.length ⟨id, 0#usize⟩ dense ∧ dense.bind (alpha names) = p

theorem output_kept {spell : Nat → Sym} {before after : Slice Node} {names oldNames : List Usize}
    {id : Usize} {p : Pat} (stored : OutputAt spell before oldNames id p) (nodesKept : Keeps before after)
    (namesKept : NamesKept oldNames names) : OutputAt spell after names id p := by
  obtain ⟨dense, term, rfl⟩ := stored
  refine ⟨dense, term_kept nodesKept (read_prefix_length namesKept) term, RwLog.Term.bind_congr ?_⟩
  intro i present
  have inside := term.variables_lt i present
  have read := List.getElem?_eq_getElem inside
  simp [alpha, read, namesKept _ _ read]

theorem alpha_surjective {W : Type} {names : List Usize} (distinct : names.Nodup)
    (values : Nat → RwLog.Term W) :
    ∃ raw : Nat → RwLog.Term W, ∀ i (bound : i < names.length), raw names[i].val = values i := by
  classical
  let raw (i : Nat) := if found : ∃ j, ∃ inNames : j < names.length, names[j].val = i then
    values (Classical.choose found) else values 0
  have recovered : ∀ i (bound : i < names.length), raw names[i].val = values i := by
    intro i inside
    dsimp only [raw]
    split
    · rename_i found
      obtain ⟨otherInside, other⟩ := Classical.choose_spec found
      have same : names[Classical.choose found] = names[i] := UScalar.eq_of_val_eq other
      have positions := List.Nodup.getElem_inj_iff distinct (i := Classical.choose found) (j := i) (hi := otherInside) (hj := inside)
      rw [positions.mp same]
    · rename_i notFound
      exact (notFound ⟨i, inside, rfl⟩).elim
  exact ⟨raw, recovered⟩

/-- Every output variable has a unique raw identifier. Dense and original
valuations induce the same family on a read-back term and its source. -/
theorem output_valuations {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize}
    {id : Usize} {p : Pat} (stored : OutputAt spell nodes names id p) (distinct : names.Nodup) :
    ∃ dense, TermAt nodes spell names.length ⟨id, 0#usize⟩ dense ∧
      (∀ {W : Type} (raw : Nat → RwLog.Term W),
        dense.bind (fun i => raw (names[i]?.getD 0#usize).val) = p.bind raw) ∧
      (∀ {W : Type} (values : Nat → RwLog.Term W), ∃ raw : Nat → RwLog.Term W,
        (∀ i (bound : i < names.length), raw names[i].val = values i) ∧ p.bind raw = dense.bind values) := by
  obtain ⟨dense, observed, rfl⟩ := stored
  refine ⟨dense, observed, ?_, ?_⟩
  · intro W raw
    simp [alpha, RwLog.Term.bind_bind]
  · intro W values
    obtain ⟨raw, recovered⟩ := alpha_surjective distinct values
    refine ⟨raw, recovered, ?_⟩
    rw [RwLog.Term.bind_bind]
    apply RwLog.Term.bind_congr
    intro i used
    have inside := observed.variables_lt i used
    simpa [alpha, List.getElem?_eq_getElem inside] using recovered i inside

def AlphaCursor (names : List Usize) (raw index : Usize) : Prop :=
  index.val ≤ names.length ∧ (∀ i : Nat, i < index.val → names[i]? ≠ some raw)

inductive VariableStep (before : readback.Reifier) (root : View) (raw index : Usize) :
    readback.Reifier → Prop where
  | resolve (names : alloc.vec.Vec Usize)
      (found : names.val[index.val]? = some raw)
      (keeps : NamesKept before.names.val names.val)
      (distinct : names.val.Nodup) :
      VariableStep before root raw index
        { before with phase := .Append root (.Var index), names := names }
  | search (cursor : Usize) (next : cursor.val = index.val + 1) (active : AlphaCursor before.names.val raw cursor) :
      VariableStep before root raw index { before with phase := .Variable root raw cursor }

/-- The actual variable phase either extends the dense name bank by a new
raw variable, reuses its existing slot, or advances the search cursor. -/
theorem variable_step_spec (before : readback.Reifier) (ctx : ReadContext)
    (nodes : alloc.vec.Vec Node) (root : View) (raw index : Usize)
    (phase : before.phase = .Variable root raw index)
    (active : AlphaCursor before.names.val raw index) (distinct : before.names.val.Nodup)
    (room : before.names.val.length < Usize.max) :
    before.step ctx.scope ctx.source nodes ⦃ event after recent =>
      event = .Pending ∧ recent = nodes ∧ VariableStep before root raw index after ⦄ := by
  simp only [readback.Reifier.step, phase]
  rw [Runtime.Term.slice_get_list, Runtime.Term.deref_list, bind_ok]
  cases read : before.names.val[index.val]? with
  | none =>
    have endOfBank := Nat.le_antisymm active.1 (List.getElem?_eq_none_iff.mp read)
    have absent : raw ∉ before.names.val := by
      intro occurrence
      obtain ⟨i, hi, selected⟩ := List.mem_iff_getElem.mp occurrence
      have earlier : i < index.val := by omega
      exact active.2 i earlier ((List.getElem?_eq_getElem hi).trans (congrArg some selected))
    step with alloc.vec.Vec.push_spec before.names raw room as ⟨added, pushed⟩
    refine .resolve added ?_ ?_ ?_
    · rw [pushed, endOfBank]
      simp
    · rw [pushed]
      exact names_append _ _
    · rw [pushed]
      refine List.nodup_append.mpr ⟨distinct, by simp, ?_⟩
      intro left present right singleton equal
      have rawEq : right = raw := by simpa using singleton
      exact absent ((equal.trans rawEq) ▸ present)
  | some seen =>
    by_cases same : seen = raw
    · subst seen
      simp only [ite_true, WP.spec_ok]
      exact ⟨rfl, rfl, .resolve before.names read (.refl _) distinct⟩
    · simp only [same, ite_false]
      have inside := (List.getElem?_eq_some_iff.mp read).1
      step with UScalar.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨cursor, advanced⟩
      refine .search cursor (by simpa using advanced) ⟨by scalar_tac, ?_⟩
      intro i prior found
      have cursorValue : cursor.val = index.val + 1 := by simpa using advanced
      by_cases earlier : i < index.val
      · exact active.2 i earlier found
      · have equal : i = index.val := by omega
        subst i
        exact same (Option.some.inj (read.symm.trans found))

end RwLogVerified.DirectReference
