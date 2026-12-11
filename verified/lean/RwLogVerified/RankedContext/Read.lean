import RwLogVerified.RankedContext.View

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.RankedContext

open RwLog.Optimized.RankedContext (Frame ground plug)
open RwLog.Optimized.TermView (ScopedTerm)
open ContextIndex (WordAt)

private theorem probe_constructor (leaf : context_grammar.Leaf) (first : Sym) (rest : List Sym)
    (found : Option context_grammar.Head)
    (h : found.map (ContextGrammar.decodeHead label) = ContextIndex.sourceHead label leaf (first :: rest) 0) :
    ∃ code, found = some (.Constructor code) ∧ label code.val = first := by
  cases found with
  | none => simp [ContextIndex.sourceHead] at h
  | some raw =>
    cases raw with
    | Constructor code =>
      exact ⟨code, rfl, by simpa [ContextIndex.sourceHead, ContextGrammar.decodeHead] using h⟩
    | Leaf tail => simp [ContextIndex.sourceHead, ContextGrammar.decodeHead] at h

private theorem probe_leaf (leaf : context_grammar.Leaf) (found : Option context_grammar.Head)
    (h : found.map (ContextGrammar.decodeHead label) = ContextIndex.sourceHead label leaf [] 0) :
    ∃ raw, found = some (.Leaf raw) := by
  cases found with
  | none => simp [ContextIndex.sourceHead] at h
  | some raw =>
    cases raw with
    | Constructor code => simp [ContextIndex.sourceHead, ContextGrammar.decodeHead] at h
    | Leaf tail => exact ⟨tail, rfl⟩

/-- Materialize one head while retaining the live window and the shared sibling
handle. The number of compressed path visits is bounded by the allowance and
the rule count. Ground-node reads take no path visits. -/
theorem read_spec (names : Nat → Sym) (index : ranked_context.Index) (terms : List GTerm)
    (labels : List (List Sym)) (view : ranked_context.View) (term : ScopedTerm) (allowance : Usize)
    (hIndex : At names index terms labels) (hView : ViewAt index terms labels view term) :
    ranked_context.read index view allowance ⦃ out =>
      ContextReportAt names index terms labels view term allowance out ∧ out.visited.val ≤ labels.length ⦄ := by
  unfold ranked_context.read
  cases view with
  | Ground id =>
    obtain ⟨source, hSource, rfl⟩ := hView
    dsimp only
    step with read_ground_spec names index terms labels id source hIndex.ground hSource as ⟨out, hOut⟩
    cases out with
    | Ok head => exact ⟨⟨Nat.zero_le _, hOut⟩, Nat.zero_le _⟩
    | Err e => exact False.elim hOut
  | Context path tail =>
    obtain ⟨word, frames, t, hWord, hFrames, hTail, rfl⟩ := hView
    dsimp only
    step with valid_tail_spec names index terms tail hIndex.ground as ⟨ready, hReady⟩
    split
    · let window : context_index.View := { path, leaf := .Atom 0#u32 }
      step with ContextIndex.root_spec label index.paths labels window allowance hIndex.paths as ⟨probe, hProbe⟩
      have hb := (ContextIndex.ProbeAt.visit_bound hIndex.paths hProbe).1
      have ha : probe.visited.val ≤ allowance.val := hb.trans (Nat.min_le_left _ _)
      have hl : probe.visited.val ≤ labels.length := by
        have hv := hb.trans (Nat.min_le_right _ _)
        rwa [hIndex.paths.count] at hv
      cases hRoot : probe.head with
      | Err e =>
        have hFailure := hProbe
        unfold ContextIndex.ProbeAt at hFailure
        rw [hRoot] at hFailure
        cases e with
        | InvalidView =>
          have hn := hFailure.1
          change WordAt labels path = none at hn
          rw [hWord] at hn
          contradiction
        | OutsideView => exact False.elim hFailure
        | VisitLimit =>
          obtain ⟨actual, hActual, hPositive, hSpent, hLimit⟩ := hFailure
          have he := Option.some.inj (hActual.symm.trans hWord)
          subst actual
          have hAtLimit : probe.visited = allowance := by scalar_tac
          have hNonempty : word ≠ [] := by
            intro he
            rw [he, List.length_nil] at hPositive
            omega
          rw [WP.spec_ok]
          exact ⟨⟨ha, hAtLimit, path, tail, word, rfl, hWord, hNonempty, hLimit⟩, hl⟩
      | Ok found =>
        have hFound := hProbe
        unfold ContextIndex.ProbeAt at hFound
        rw [hRoot] at hFound
        obtain ⟨actual, hActual, hShape, _, _, _⟩ := hFound
        have he := Option.some.inj (hActual.symm.trans hWord)
        subst actual
        cases word with
        | nil =>
          cases hFrames
          obtain ⟨raw, hLeaf⟩ := probe_leaf window.leaf found hShape
          rw [hLeaf]
          cases tail with
          | Ground id =>
            obtain ⟨source, hGet, rfl⟩ := hTail
            dsimp only
            step with read_ground_spec names index terms labels id source hIndex.ground hGet as ⟨out, hOut⟩
            cases out with
            | Ok head => exact ⟨⟨ha, hOut⟩, hl⟩
            | Err e => exact False.elim hOut
          | Variable var =>
            dsimp only
            rw [WP.spec_ok]
            exact ⟨⟨ha, hTail⟩, hl⟩
        | cons first remaining =>
          cases hFrames with
          | cons hFrame hRemaining =>
            obtain ⟨code, hFound, hLabel⟩ := probe_constructor window.leaf first remaining found hShape
            rw [hFound]
            have hPath : WordAt labels window.path = some (label code.val :: remaining) := by
              rwa [hLabel]
            have hFrame' := hLabel.symm ▸ hFrame
            dsimp only
            step with read_frame_spec names index terms labels window tail code _ remaining hIndex hPath hFrame'
              as ⟨out, hOut⟩
            have hHead := FrameReadAt.head (names := names) hOut hTail hRemaining
            cases out with
            | Ok head => exact ⟨⟨ha, hHead⟩, hl⟩
            | Err e => exact False.elim hHead
    · rename_i hBad
      exact False.elim (hBad (hReady.mpr ⟨t, hTail⟩))

end RwLogVerified.RankedContext
