import RwLogVerified.ContextPrefix.Scan

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.ContextPrefix

open RwLog.Optimized.ContextGrammar (plug)
open RwLogVerified.ContextGrammar (Symbols decodeLeaf)
open RwLogVerified.ContextMatch (decodeVar)
open ContextIndex (Index View WordAt denote)

private theorem shares_hole_spec (names : Symbols) (key : term_view.ScopedVar)
    (leaf : context_grammar.Leaf) :
    context_prefix.shares_hole key leaf ⦃ out =>
      out = true ↔ decodeLeaf names leaf = .variable (decodeVar key) ⦄ := by
  cases leaf with
  | Atom symbol => simp [context_prefix.shares_hole, decodeLeaf]
  | Variable rigid =>
    unfold context_prefix.shares_hole
    dsimp only
    split
    · have he : rigid.scope.val = key.scope.val := by scalar_tac
      simp only [WP.spec_ok, decide_eq_true_eq, decodeLeaf, decodeVar,
        Optimized.ContextGrammar.Leaf.variable.injEq, Optimized.TermView.ScopedVar.mk.injEq,
        he, true_and]
      constructor <;> intro hh <;> scalar_tac
    · rename_i hs
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, decodeLeaf, decodeVar,
        Optimized.ContextGrammar.Leaf.variable.injEq, Optimized.TermView.ScopedVar.mk.injEq]
      rintro ⟨he, _⟩
      apply hs
      scalar_tac

private theorem empty_report (names : Symbols) (words : List (List Sym)) (prefixSymbols : Slice U32)
    (hole : term_view.ScopedVar) (target : View) (comparisonLimit visitLimit : Usize) (outcome : context_prefix.Outcome)
    (h : Decision names words prefixSymbols hole target comparisonLimit visitLimit ⟨outcome, 0#usize, 0#usize⟩) :
    ReportAt names words prefixSymbols hole target comparisonLimit visitLimit ⟨outcome, 0#usize, 0#usize⟩ :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h⟩

/-- The literal prefix is checked directly against the indexed target.
When the matcher succeeds its compressed binding is the unique source
instantiation of the hole, and a mismatch rules out every instantiation. -/
theorem match_prefix_spec {names : Symbols} (hn : Function.Injective names) (index : Index)
    (words : List (List Sym)) (prefixSymbols : Slice U32) (hole : term_view.ScopedVar)
    (target : View) (comparisonLimit visitLimit : Usize) (h : ContextIndex.At names index words) :
    context_prefix.match_prefix index prefixSymbols hole target comparisonLimit visitLimit ⦃ report =>
      ReportAt names words prefixSymbols hole target comparisonLimit visitLimit report ⦄ := by
  have hlen : (spelled names prefixSymbols).length = prefixSymbols.val.length := by simp [spelled]
  unfold context_prefix.match_prefix
  step with shares_hole_spec names hole target.leaf as ⟨shared, hshare⟩
  split
  · rename_i hs
    rw [WP.spec_ok]
    exact empty_report names words prefixSymbols hole target comparisonLimit visitLimit .Unsupported
      ⟨fun hr => hr (hshare.mp hs), rfl, rfl⟩
  · rename_i hs
    have hrigid : Rigid names hole target := fun hr => hs (hshare.mpr hr)
    step with UScalar.cast_inBounds_spec .U64 prefixSymbols.len (usize_cast_bound prefixSymbols.len) as ⟨count, hcount⟩
    step with ContextIndex.split_spec names index words target count h as ⟨split, hsplit⟩
    cases split with
    | Err error =>
      cases error with
      | InvalidView =>
        rw [WP.spec_ok]
        exact empty_report names words prefixSymbols hole target comparisonLimit visitLimit .InvalidView ⟨hsplit, rfl, rfl⟩
      | VisitLimit => exact False.elim hsplit
      | OutsideView =>
        obtain ⟨word, hw, hshort⟩ := hsplit
        rw [WP.spec_ok]
        apply empty_report names words prefixSymbols hole target comparisonLimit visitLimit .NoMatch
        refine ⟨word, hw, ?_⟩
        intro σ hterm
        rw [bind_pattern] at hterm
        have hb := ((plug_instance_iff _ _ _ _).mp hterm).1
        have he : count.val = (spelled names prefixSymbols).length := by rw [hlen, hcount]; rfl
        omega
    | Ok parts =>
      dsimp only
      obtain ⟨word, hw, hfit, _, hroot, hleaf, _, hsuffix⟩ := hsplit
      have hc : count.val = prefixSymbols.val.length := hcount
      have hf : prefixSymbols.val.length ≤ word.length := by rwa [← hc]
      split
      · have hsmall : comparisonLimit.val < prefixSymbols.val.length := by scalar_tac
        rw [WP.spec_ok]
        exact empty_report names words prefixSymbols hole target comparisonLimit visitLimit .ComparisonLimit
          ⟨word, hw, hf, hsmall, rfl, rfl⟩
      · have hcap : prefixSymbols.val.length ≤ comparisonLimit.val := by scalar_tac
        step with scan_spec hn index words target prefixSymbols word visitLimit h hw hf as ⟨scan, hscan⟩
        have hcmp : scan.compared.val ≤ prefixSymbols.val.length := hlen ▸ hscan.compared
        have hcomp : scan.compared.val ≤ min prefixSymbols.val.length comparisonLimit.val :=
          Nat.le_min.mpr ⟨hcmp, hcmp.trans hcap⟩
        have finish (outcome : context_prefix.Outcome)
            (hwork : visitLimit.val - scan.remaining.val ≤ (scan.compared.val +
              (match outcome with | .VisitLimit => 1 | _ => 0)) * (target.path.root.val + 1))
            (hdecide : ∀ spent : Usize, spent.val = visitLimit.val - scan.remaining.val →
              Decision names words prefixSymbols hole target comparisonLimit visitLimit ⟨outcome, scan.compared, spent⟩) :
            (do let spent ← visitLimit - scan.remaining
                ok ({ outcome, compared := scan.compared, visited := spent } : context_prefix.Report)) ⦃ report =>
              ReportAt names words prefixSymbols hole target comparisonLimit visitLimit report ⦄ := by
          step with Usize.sub_spec (x := visitLimit) (y := scan.remaining) hscan.room as ⟨spent, hspent, _⟩
          have hbudget : spent.val ≤ visitLimit.val := by rw [hspent]; exact Nat.sub_le _ _
          exact ⟨hcomp, hbudget, hspent.symm ▸ hwork, hdecide spent hspent⟩
        have hresult := hscan.result
        cases hstatus : scan.status with
        | InvalidView =>
          rw [ScanResult, hstatus] at hresult
          exact False.elim hresult
        | Same =>
          rw [ScanResult, hstatus] at hresult
          obtain ⟨hcompared, hp⟩ := hresult
          have hpref := hp.take (hlen.symm ▸ hf)
          let residual := plug (word.drop count.val) (decodeLeaf names target.leaf).denote
          have hdenote : denote names words parts.suffix = some residual := by
            simp [denote, hsuffix, hleaf, residual]
          simp only [bind_ok]
          apply finish (.Bound ⟨hole, parts.suffix⟩)
          · have hk := hscan.visits
            simpa only [attempted, hstatus, Nat.add_zero] using hk
          · intro spent _
            refine ⟨word, residual, hw, hdenote, rfl, hroot, hleaf, hcompared.trans hlen,
              suffix_fresh _ _ _ hrigid, ?_⟩
            intro σ
            rw [bind_pattern, plug_instance_iff]
            have hn : (spelled names prefixSymbols).length ≤ word.length := hlen.symm ▸ hf
            have he : count.val = (spelled names prefixSymbols).length := hc.trans hlen.symm
            simp [hpref, hn, residual, he]
        | Different =>
          rw [ScanResult, hstatus] at hresult
          obtain ⟨i, hposition, _, hneq⟩ := hresult
          have hi : i < (spelled names prefixSymbols).length := by have := hscan.compared; omega
          simp only [bind_ok]
          apply finish .NoMatch
          · simpa only [attempted, hstatus, Nat.add_zero] using hscan.visits
          · intro spent _
            refine ⟨word, hw, fun σ heq => ?_⟩
            rw [bind_pattern] at heq
            have hp := ((plug_instance_iff _ _ _ _).mp heq).2.1
            apply hneq
            rw [← hp, List.getElem?_take_of_lt hi]
        | VisitLimit =>
          rw [ScanResult, hstatus] at hresult
          obtain ⟨hzero, hpartial, hprevious⟩ := hresult
          simp only [bind_ok]
          apply finish .VisitLimit
          · simpa only [attempted, hstatus] using hscan.visits
          · intro spent hspent
            exact ⟨word, hw, hf, hcap, hlen ▸ hpartial, by rw [hspent, hzero, Nat.sub_zero], hprevious⟩

end RwLogVerified.ContextPrefix
