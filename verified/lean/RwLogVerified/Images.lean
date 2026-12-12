import RwLog.Trusted.Syntax
import RwlogCertificate.Funs

open Aeneas Aeneas.Std Result

namespace RwLogVerified.Images

open rwlog_certificate

abbrev Node := rwlog_certificate.rwlog_term.view.Node

private def Local (nodes : Slice Node) (slots : Slice Usize) (images : Slice Image)
    (index : Nat) : Prop :=
  match images.val[index]? with
  | none => False
  | some image =>
    match image.reason, nodes.val[image.template.val]?, nodes.val[image.output.val]? with
    | .Slot, some (.Var slot), some _ => slots.val[slot.val]? = some image.output
    | .Symbol, some (.Sym expected), some (.Sym actual) => expected = actual
    | .Application f x, some (.App a b), some (.App c d) =>
      f.val < index ∧ x.val < index ∧
        match images.val[f.val]?, images.val[x.val]? with
        | some left, some right =>
          left.template = a ∧ left.output = c ∧ right.template = b ∧ right.output = d
        | _, _ => False
    | _, _, _ => False

private theorem slice_get {α : Type} (xs : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) xs i =
      .ok xs.val[i.val]? := rfl

private theorem check_image_spec (nodes : Slice Node) (slots : Slice Usize)
    (images : Slice Image) (i : Usize) :
    check_image nodes slots images i ⦃ accepted =>
      accepted = true ↔ Local nodes slots images i.val ⦄ := by
  unfold check_image Local
  simp only [slice_get, Std.bind_ok]
  cases observed : images.val[i.val]? with
  | none => simp [WP.spec_ok]
  | some image =>
    cases source : nodes.val[image.template.val]? <;>
      cases target : nodes.val[image.output.val]? <;>
      simp [source, target, WP.spec_ok]
    rename_i template output
    cases image.reason with
    | Slot =>
      cases template <;> simp [WP.spec_ok]
      case Var slot =>
        cases slots.val[slot.val]? <;> simp [WP.spec_ok]
    | Symbol => cases template <;> cases output <;> simp [WP.spec_ok]
    | Application f x =>
      by_cases left : f.val < i.val <;> by_cases right : x.val < i.val
      all_goals
        simp [Nat.not_le.mpr, Nat.le_of_not_gt, left, right, WP.spec_ok]
        cases template <;> cases output <;> simp [left, right]
      all_goals
        cases images.val[f.val]? <;> cases images.val[x.val]? <;> simp [WP.spec_ok]
      repeat' split <;> simp_all [WP.spec_ok]

private def Prefix (nodes : Slice Node) (slots : Slice Usize) (images : Slice Image)
    (count : Nat) : Prop :=
  ∀ i < count, Local nodes slots images i

private theorem check_images_loop_spec (nodes : Slice Node) (slots : Slice Usize)
    (images : Slice Image) (initial : Usize) (bound : initial.val ≤ images.val.length)
    (earlier : Prefix nodes slots images initial.val) :
    check_images_loop nodes slots images initial ⦃ accepted =>
      accepted = true ↔ Prefix nodes slots images images.val.length ⦄ := by
  unfold check_images_loop
  apply loop.spec_decr_nat (fun i : Usize => images.val.length - i.val)
    (fun i => i.val ≤ images.val.length ∧ Prefix nodes slots images i.val)
  · intro i ⟨iBound, iPrefix⟩
    unfold check_images_loop.body
    dsimp only
    split
    · have inside : i.val < images.val.length := by scalar_tac
      refine WP.spec_bind (check_image_spec nodes slots images i) fun accepted valid => ?_
      cases accepted with
      | false =>
        have rejected : ¬ Prefix nodes slots images images.val.length :=
          fun checked => Bool.false_ne_true (valid.mpr (checked i.val inside))
        exact (WP.spec_ok _).mpr (by simp [rejected])
      | true =>
        simp only [ite_true]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, nextVal⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        by_cases h : j < i.val
        · exact iPrefix j h
        · have equal : j = i.val := by omega
          exact equal ▸ valid.mp rfl
    · have atEnd : i.val = images.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using iPrefix)
  · exact ⟨bound, earlier⟩

/-- Every issued term handle has the interpretation of its immutable record. -/
structure ArenaAt (nodes : Slice Node) (spell : Usize → RwLog.Sym)
    (term : Usize → RwLog.Pat) : Prop where
  var : ∀ {id slot}, nodes.val[id.val]? = some (.Var slot) → term id = .var slot.val
  sym : ∀ {id symbol}, nodes.val[id.val]? = some (.Sym symbol) → term id = .sym (spell symbol)
  app : ∀ {id f x}, nodes.val[id.val]? = some (.App f x) → term id = .app (term f) (term x)

/-- Only slots used by a checked template need bindings. -/
def substitution (slots : Slice Usize) (term : Usize → RwLog.Pat) (slot : Nat) : RwLog.Pat :=
  (slots.val[slot]?.map term).getD (.var slot)

/-- Every variable used by a template is backed by a checked slot image. -/
def Supports (images : Slice Image) (slots : Slice Usize) (term : Usize → RwLog.Pat)
    (template : Usize) : Prop :=
  ∀ slot ∈ (term template).vars, ∃ (i : Nat) (leaf : Image),
    images.val[i]? = some leaf ∧ leaf.reason = .Slot ∧
      term leaf.template = .var slot ∧ slots.val[slot]? = some leaf.output

private theorem image_is_instance {nodes : Slice Node} {slots : Slice Usize}
    {images : Slice Image} {spell : Usize → RwLog.Sym} {term : Usize → RwLog.Pat}
    (arena : ArenaAt nodes spell term) (checked : Prefix nodes slots images images.val.length)
    (index : Nat) (image : Image) (observed : images.val[index]? = some image) :
    term image.output = (term image.template).bind (substitution slots term) ∧
      Supports images slots term image.template := by
  induction index using Nat.strong_induction_on generalizing image with
  | h index ih =>
    have inside := List.getElem?_eq_some_iff.mp observed
    have valid := checked index inside.1
    unfold Local at valid
    rw [observed] at valid
    cases inp : nodes.val[image.template.val]? <;> cases out : nodes.val[image.output.val]? <;>
      cases reason : image.reason <;> simp only [inp, out, reason] at valid
    case some.some.Slot t u =>
      cases t <;> simp only at valid
      case Var s =>
        have decoded := arena.var inp
        refine ⟨by rw [decoded]; simp [substitution, valid], ?_⟩
        intro slot appears
        have same : slot = s.val := by simpa [decoded, RwLog.Term.vars] using appears
        subst slot
        exact ⟨index, image, observed, reason, decoded, valid⟩
    case some.some.Symbol t u =>
      cases t <;> cases u <;> simp only at valid
      case Sym.Sym a b => simp [arena.sym inp, arena.sym out, valid, Supports, RwLog.Term.vars]
    case some.some.Application t u f x =>
      cases t <;> cases u <;> simp only at valid
      case App.App a b c d =>
        obtain ⟨fEarlier, xEarlier, children⟩ := valid
        cases leftAt : images.val[f.val]? <;> cases rightAt : images.val[x.val]? <;>
          simp only [leftAt, rightAt] at children
        case some.some left right =>
          obtain ⟨lf, lo, rt, ro⟩ := children
          obtain ⟨leftEq, leftSlots⟩ := ih f.val fEarlier left leftAt
          obtain ⟨rightEq, rightSlots⟩ := ih x.val xEarlier right rightAt
          have decoded := arena.app inp
          constructor
          · rw [decoded, arena.app out, RwLog.Term.bind_app]
            rw [← lo, ← ro, ← lf, ← rt, leftEq, rightEq]
          · intro slot appears
            rw [decoded, RwLog.Term.vars, List.mem_append, ← lf, ← rt] at appears
            rcases appears with inLeft | inRight
            · exact leftSlots slot inLeft
            · exact rightSlots slot inRight

/-- The extracted checker establishes substitution and coverage of every variable it uses. -/
theorem check_images_with_support (nodes : Slice Node) (slots : Slice Usize) (images : Slice Image)
    {spell : Usize → RwLog.Sym} {term : Usize → RwLog.Pat}
    (arena : ArenaAt nodes spell term) :
    check_images nodes slots images ⦃ accepted => accepted = true →
      ∀ (index : Nat) (image : Image), images.val[index]? = some image →
        term image.output = (term image.template).bind (substitution slots term) ∧
          Supports images slots term image.template ⦄ := by
  apply WP.spec_mono (check_images_loop_spec nodes slots images 0#usize (by simp) (by simp [Prefix]))
  intro accepted checked yes index image observed
  exact image_is_instance arena (checked.mp yes) index image observed

/-- The actual extracted Rust checker certifies every listed symbolic substitution. -/
theorem check_images_spec (nodes : Slice Node) (slots : Slice Usize) (images : Slice Image)
    {spell : Usize → RwLog.Sym} {term : Usize → RwLog.Pat}
    (arena : ArenaAt nodes spell term) :
    check_images nodes slots images ⦃ accepted => accepted = true →
      ∀ (index : Nat) (image : Image), images.val[index]? = some image →
        term image.output = (term image.template).bind (substitution slots term) ⦄ :=
  WP.spec_mono (check_images_with_support nodes slots images arena)
    (fun _ checked yes index image read => (checked yes index image read).1)

end RwLogVerified.Images
