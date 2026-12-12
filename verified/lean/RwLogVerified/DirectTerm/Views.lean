import RwlogCertificate.Funs
import RwLog.Kernel.Solve

/-! The extracted root reads and indexed walks on scoped immutable terms. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate.rwlog_term RwLog

abbrev Node := view.Node
abbrev View := view.View
abbrev Head := view.Head
abbrev Error := view.Error

def HeadAt (nodes : Slice Node) (width : Nat) (v : View) : Head → Prop
  | .Var slot => ∃ raw, nodes.val[v.term.val]? = some (.Var raw) ∧
      slot.val = v.offset.val + raw.val ∧ slot.val < width
  | .Sym symbol => nodes.val[v.term.val]? = some (.Sym symbol)
  | .App left right => nodes.val[v.term.val]? = some (.App left.term right.term) ∧
      left.offset = v.offset ∧ right.offset = v.offset ∧
      left.term.val < v.term.val ∧ right.term.val < v.term.val

/-- A mathematical interpretation of a view without applying substitutions. -/
inductive TermAt (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) : View → Pat → Prop where
  | var {v : View} {slot : Usize} (root : HeadAt nodes width v (.Var slot)) :
      TermAt nodes symbol width v (.var slot.val)
  | sym {v : View} {code : Usize} (root : HeadAt nodes width v (.Sym code)) :
      TermAt nodes symbol width v (.sym (symbol code.val))
  | app {v left right : View} {a b : Pat} (root : HeadAt nodes width v (.App left right))
      (first : TermAt nodes symbol width left a) (second : TermAt nodes symbol width right b) :
      TermAt nodes symbol width v (.app a b)

theorem slice_get_list {α : Type} (slice : Slice α) (index : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) slice index =
      .ok slice.val[index.val]? := rfl

def UnaryLocalAt (nodes : Slice Node) (term symbol slot : Usize) : Prop :=
  ∃ function argument,
    nodes.val[term.val]? = some (.App function argument) ∧
    nodes.val[function.val]? = some (.Sym symbol) ∧
    nodes.val[argument.val]? = some (.Var slot)

theorem deref_list {α : Type} (vector : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref vector).val = vector.val := by
  simp only [alloc.vec.Vec.deref, Slice.from_val]

def ReadAt (nodes : Slice Node) (width : Nat) (v : View) :
    core.result.Result Head Error → Prop
  | .Ok head => HeadAt nodes width v head
  | .Err .Malformed => ¬ ∃ head, HeadAt nodes width v head
  | .Err .Limit => False

theorem read_spec (nodes : Slice Node) (v : View) (width : Usize) :
    view.read nodes v width ⦃ answer => ReadAt nodes width.val v answer ⦄ := by
  rw [view.read, slice_get_list, bind_ok]
  cases observed : nodes.val[v.term.val]? with
  | none =>
    apply (WP.spec_ok _).mpr
    rintro ⟨head, known⟩
    cases head <;> simp [HeadAt, observed] at known
  | some node =>
    cases node with
    | Var raw =>
      simp only [lift, bind_ok]
      have checked := Usize.checked_add_bv_spec v.offset raw
      cases result : Usize.checked_add v.offset raw with
      | none =>
        rw [result] at checked
        apply (WP.spec_ok _).mpr
        rintro ⟨head, known⟩
        cases head with
        | Var slot =>
          simp [HeadAt, observed] at known
          scalar_tac
        | Sym code => simp [HeadAt, observed] at known
        | App l r => simp [HeadAt, observed] at known
      | some slot =>
        rw [result] at checked
        dsimp only
        split
        · exact (WP.spec_ok _).mpr ⟨raw, observed, checked.2.1, by scalar_tac⟩
        · apply (WP.spec_ok _).mpr
          rintro ⟨head, known⟩
          cases head with
          | Var index =>
            simp [HeadAt, observed] at known
            scalar_tac
          | Sym code => simp [HeadAt, observed] at known
          | App l r => simp [HeadAt, observed] at known
    | Sym code => exact (WP.spec_ok _).mpr observed
    | App left right =>
      dsimp only
      split
      · split
        · exact (WP.spec_ok _).mpr ⟨observed, rfl, rfl, by scalar_tac, by scalar_tac⟩
        · apply (WP.spec_ok _).mpr
          rintro ⟨head, known⟩
          cases head with
          | Var slot => simp [HeadAt, observed] at known
          | Sym code => simp [HeadAt, observed] at known
          | App l r =>
            simp [HeadAt, observed] at known
            scalar_tac
      · apply (WP.spec_ok _).mpr
        rintro ⟨head, known⟩
        cases head with
        | Var slot => simp [HeadAt, observed] at known
        | Sym code => simp [HeadAt, observed] at known
        | App l r =>
          simp [HeadAt, observed] at known
          scalar_tac

def FreeHead (bindings : Slice (Option View)) : Head → Prop
  | .Var slot => bindings.val[slot.val]? = some none
  | _ => True

def Ready (nodes : Slice Node) (bindings : Slice (Option View)) (v : View) (head : Head) : Prop :=
  HeadAt nodes bindings.val.length v head ∧ FreeHead bindings head

def Link (nodes : Slice Node) (bindings : Slice (Option View)) (v next : View) : Prop :=
  ∃ slot, HeadAt nodes bindings.val.length v (.Var slot) ∧ bindings.val[slot.val]? = some (some next)

def HopAt (nodes : Slice Node) (bindings : Slice (Option View)) (v : View) :
    core.result.Result view.Hop Error → Prop
  | .Ok (.Ready head) => Ready nodes bindings v head
  | .Ok (.Link next) => Link nodes bindings v next
  | .Err .Malformed => ¬ ∃ head, HeadAt nodes bindings.val.length v head
  | .Err .Limit => False

private theorem residual (value : Type) (reason : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      value (core.convert.FromSame Error) (.Err reason) = ok (.Err reason) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem hop_spec (nodes : Slice Node) (bindings : Slice (Option View)) (v : View) :
    view.hop nodes bindings v ⦃ answer => HopAt nodes bindings v answer ⦄ := by
  rw [view.hop]
  step with read_spec nodes v bindings.len as ⟨answer, raw⟩
  cases answer with
  | Err reason =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
    cases reason <;> exact raw
  | Ok head =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    cases head with
    | Var slot =>
      dsimp only
      have root : HeadAt nodes bindings.val.length v (.Var slot) := raw
      have inside : slot.val < bindings.val.length := by
        obtain ⟨_, _, _, bound⟩ := root
        exact bound
      have loaded := List.getElem?_eq_getElem inside
      rw [slice_get_list, loaded, bind_ok]
      cases entry : bindings.val[slot.val] with
      | none => exact (WP.spec_ok _).mpr ⟨root, loaded.trans (congrArg some entry)⟩
      | some next => exact (WP.spec_ok _).mpr ⟨slot, root, loaded.trans (congrArg some entry)⟩
    | Sym code => exact (WP.spec_ok _).mpr ⟨raw, trivial⟩
    | App left right => exact (WP.spec_ok _).mpr ⟨raw, trivial⟩

inductive RootPath (nodes : Slice Node) (bindings : Slice (Option View)) (start : View) :
    Nat → View → Prop where
  | root : RootPath nodes bindings start 0 start
  | next {count : Nat} {current next : View} (steps : RootPath nodes bindings start count current)
      (edge : Link nodes bindings current next) : RootPath nodes bindings start (count + 1) next

end RwLogVerified.Runtime.Term
