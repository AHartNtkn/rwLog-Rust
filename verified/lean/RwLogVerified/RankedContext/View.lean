import RwLogVerified.RankedContext.Compile

open Aeneas Aeneas.Std Result alloc.vec rwlog_core RwLog

namespace RwLogVerified.RankedContext

open RwLog.Optimized.RankedContext (Frame ground plug)
open RwLog.Optimized.TermView (ScopedTerm)
open ContextIndex (WordAt)

theorem valid_tail_spec (names : Nat → Sym) (index : ranked_context.Index) (terms : List GTerm)
    (tail : ranked_context.Tail) (h : GroundAt names index.ground.val terms) :
    ranked_context.valid_tail index tail ⦃ out => out = true ↔ ∃ term, TailAt terms tail term ⦄ := by
  unfold ranked_context.valid_tail
  cases tail with
  | Variable var =>
    rw [WP.spec_ok]
    exact ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
  | Ground id =>
    dsimp only
    rw [WP.spec_ok]
    constructor
    · intro hValid
      have hi : id.val < terms.length := by rw [← h.size]; scalar_tac
      exact ⟨ground terms[id.val], terms[id.val], List.getElem?_eq_getElem hi, rfl⟩
    · rintro ⟨_, term, hTerm, _⟩
      have hi : id.val < index.ground.val.length :=
        h.size.symm ▸ (List.getElem?_eq_some_iff.mp hTerm).1
      scalar_tac

def InstantiateAt (index : ranked_context.Index) (terms : List GTerm) (labels : List (List Sym))
    (root : Usize) (tail : ranked_context.Tail) : Option ranked_context.View → Prop
  | none => labels[root.val]? = none ∨ ¬ ∃ term, TailAt terms tail term
  | some view => ∃ path word term, view = .Context path tail ∧ path.root = root ∧
    path.start.val = 0 ∧ labels[root.val]? = some word ∧ WordAt labels path = some word ∧
    ViewAt index terms labels view term

theorem instantiate_spec (names : Nat → Sym) (index : ranked_context.Index)
    (terms : List GTerm) (labels : List (List Sym)) (root : Usize) (tail : ranked_context.Tail)
    (h : At names index terms labels) :
    ranked_context.instantiate index root tail ⦃ out => InstantiateAt index terms labels root tail out ⦄ := by
  unfold ranked_context.instantiate
  step with valid_tail_spec names index terms tail h.ground as ⟨ready, hReady⟩
  split
  · rename_i hv
    obtain ⟨t, hTail⟩ := hReady.mp hv
    step with ContextIndex.span_spec label index.paths labels root (.Atom 0#u32) h.paths as ⟨out, hOut⟩
    cases out with
    | Err err =>
      cases err with
      | InvalidView =>
        rw [WP.spec_ok]
        exact Or.inl hOut
      | OutsideView | VisitLimit => exact False.elim hOut
    | Ok view =>
      obtain ⟨hRoot, hStart, _, word, hw, hView⟩ := hOut
      obtain ⟨frames, hFrames⟩ := h.frames root.val word hw
      rw [WP.spec_ok]
      exact ⟨view.path, word, plug frames t, rfl, hRoot, hStart, hw, hView, word, frames, t,
        hView, hFrames, hTail, rfl⟩
  · rename_i hv
    rw [WP.spec_ok]
    exact Or.inr fun ht => hv (hReady.mpr ht)

def FrameReadAt (terms : List GTerm) (labels : List (List Sym))
    (remaining : List Sym) (tail : ranked_context.Tail) (frame : Frame)
    (out : core.result.Result ranked_context.Head ranked_context.ReadError) : Prop :=
  ∃ rest, WordAt labels rest = some remaining ∧
    match frame with
    | .keepLeft g => ∃ sibling : Usize, terms[sibling.val]? = some g ∧
        out = .Ok (.App (.Context rest tail) (.Ground sibling))
    | .keepRight g => ∃ sibling : Usize, terms[sibling.val]? = some g ∧
        out = .Ok (.App (.Ground sibling) (.Context rest tail))

theorem read_frame_spec (names : Nat → Sym) (index : ranked_context.Index) (terms : List GTerm)
    (labels : List (List Sym)) (view : context_index.View) (tail : ranked_context.Tail)
    (token : U32) (frame : Frame) (remaining : List Sym) (h : At names index terms labels)
    (hw : WordAt labels view.path = some (label token.val :: remaining))
    (hf : FrameAt terms index.rules.val (label token.val) frame) :
    ranked_context.read_frame index view tail token ⦃ out =>
      FrameReadAt terms labels remaining tail frame out ⦄ := by
  obtain ⟨i, raw, hLabel, hRaw, hFrame⟩ := hf
  have hi := label_injective hLabel
  subst i
  have hToken := (List.getElem?_eq_some_iff.mp hRaw).1
  unfold ranked_context.read_frame
  step with UScalar.cast_inBounds_spec .Usize token (u32_fits_usize token) as ⟨row, hRow⟩
  have hBound : row.val < index.rules.val.length := hRow.symm ▸ hToken
  split
  · scalar_tac
  · step with ContextIndex.child_spec label index.paths labels view h.paths as ⟨out, hOut⟩
    cases out with
    | Err e =>
      cases e with
      | InvalidView =>
        change WordAt labels view.path = none at hOut
        rw [hw] at hOut
        contradiction
      | OutsideView | VisitLimit => exact False.elim hOut
    | Ok next =>
      cases next with
      | none =>
        change WordAt labels view.path = some [] at hOut
        rw [hw] at hOut
        have he := Option.some.inj hOut
        cases he
      | some rest =>
        obtain ⟨actual, hActual, _, _, _, hRest⟩ := hOut
        have he := Option.some.inj (hActual.symm.trans hw)
        subst actual
        have hs : WordAt labels rest.path = some remaining := hRest
        dsimp only
        step with Vec.index_usize_spec index.rules row hBound as ⟨read, hRead⟩
        have hGet : index.rules.val[row.val]? = some read := by
          rw [List.getElem?_eq_getElem hBound, ← hRead]
        rw [hRow, hRaw] at hGet
        have hEq := Option.some.inj hGet
        subst read
        cases hFrame <;> rw [← hEq, WP.spec_ok]
        case keepLeft sibling term hTerm => exact ⟨rest.path, hs, sibling, hTerm, rfl⟩
        case keepRight sibling term hTerm => exact ⟨rest.path, hs, sibling, hTerm, rfl⟩

theorem FrameReadAt.head {names : Nat → Sym} {index : ranked_context.Index} {terms : List GTerm}
    {labels : List (List Sym)} {remaining : List Sym} {tail : ranked_context.Tail} {frame : Frame}
    {out : core.result.Result ranked_context.Head ranked_context.ReadError}
    {t : ScopedTerm} {frames : List Frame}
    (h : FrameReadAt terms labels remaining tail frame out)
    (ht : TailAt terms tail t) (hRest : FramesAt terms index.rules.val remaining frames) :
    match out with
    | .Ok head => HeadAt names index terms labels (plug (frame :: frames) t) head
    | .Err _ => False := by
  obtain ⟨rest, hWord, hFrame⟩ := h
  have hLive : ViewAt index terms labels (.Context rest tail) (plug frames t) :=
    ⟨remaining, frames, t, hWord, hRest, ht, rfl⟩
  cases frame with
  | keepLeft g =>
    obtain ⟨sibling, hTerm, rfl⟩ := hFrame
    exact ⟨plug frames t, ground g, hLive, ⟨g, hTerm, rfl⟩, rfl⟩
  | keepRight g =>
    obtain ⟨sibling, hTerm, rfl⟩ := hFrame
    exact ⟨ground g, plug frames t, ⟨g, hTerm, rfl⟩, hLive, rfl⟩

end RwLogVerified.RankedContext
