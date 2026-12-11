import RwLogVerified.ContextSource.Read
import RwLogVerified.ContextSource.Dispatch

open Aeneas Aeneas.Std Result alloc.vec rwlog_core RwLog

namespace RwLogVerified.ContextSource

open RwLog.Optimized.ContextSource (graph)
open RwLogVerified.SynthesisIndex (maxCells)

theorem prepare_spec (nm : Option Nat → Sym) (names : Nat → Name) (hNames : Function.Injective nm)
    (P : Program) (query : Rel) (arena : store.Store) (defs : Slice eval.Expr) (native : eval.Expr)
    (limit : Usize) (hInv : Inv arena) (hProgram : ProgramAt nm names arena defs P)
    (hQuery : ExprAt nm names arena native query) (hRoom : Room arena (5 * defs.val.length)) :
    context_source.prepare arena defs native limit ⦃ out next =>
      ReadFrame arena next (5 * defs.val.length) ∧ OutcomeAt nm P query out ⦄ := by
  unfold context_source.prepare
  cases hQuery <;> dsimp only
  all_goals try (rw [WP.spec_ok]; exact ⟨ReadFrame.refl hInv _, trivial⟩)
  case and lhs rhs =>
    cases lhs <;> dsimp only
    all_goals try (rw [WP.spec_ok]; exact ⟨ReadFrame.refl hInv _, trivial⟩)
    case call left =>
      cases rhs <;> dsimp only
      all_goals try (rw [WP.spec_ok]; exact ⟨ReadFrame.refl hInv _, trivial⟩)
      case call right =>
        split
        · rw [WP.spec_ok]
          exact ⟨ReadFrame.refl hInv _, trivial⟩
        · have hLeft : left.val < defs.val.length := by scalar_tac
          split
          · rw [WP.spec_ok]
            exact ⟨ReadFrame.refl hInv _, trivial⟩
          · have hRight : right.val < defs.val.length := by scalar_tac
            step with ContextIndex.max_records_spec as ⟨max, hMax⟩
            split
            · rw [WP.spec_ok]
              exact ⟨ReadFrame.refl hInv _, trivial⟩
            · split
              · rw [WP.spec_ok]
                exact ⟨ReadFrame.refl hInv _, trivial⟩
              · step with read_rows_spec nm names P arena defs hProgram hInv hRoom
                  as ⟨read, next, hFrame, hRows⟩
                cases read with
                | none =>
                  rw [WP.spec_ok]
                  exact ⟨hFrame, trivial⟩
                | some rows =>
                  obtain ⟨hCount, hRead⟩ := hRows rows rfl
                  dsimp only
                  step with ContextIndex.compile_spec (symbols nm) rows limit as ⟨compiled, hCompiled⟩
                  cases compiled with
                  | Err err =>
                    cases err <;> dsimp only <;> rw [WP.spec_ok] <;> exact ⟨hFrame, trivial⟩
                  | Ok index =>
                    obtain ⟨hRules, words, hIndex⟩ := hCompiled
                    have hn : words.length = defs.val.length := hIndex.count.symm.trans (by rwa [hRules])
                    have hi : left.val < words.length := hn.symm ▸ hLeft
                    have hj : right.val < words.length := hn.symm ▸ hRight
                    have hl := List.getElem?_eq_getElem hi
                    have hr := List.getElem?_eq_getElem hj
                    have hSource := RowsSource.compiled (hRules.symm ▸ hRead) hIndex
                    have hEq : P.pairs (.and (.call (names left.val)) (.call (names right.val))) =
                        graph words[left.val] ∩ graph words[right.val] := by
                      change P.pairs (.call (names left.val)) ∩ P.pairs (.call (names right.val)) = _
                      rw [hSource.pairs hl, hSource.pairs hr]
                    dsimp only
                    step with open_spec nm hNames P _ index words left right _ _ hIndex hl hr hEq
                      as ⟨out, hOut⟩
                    exact ⟨hFrame, hOut⟩

theorem run_spec (nm : Option Nat → Sym) (names : Nat → Name) (hNames : Function.Injective nm)
    (P : Program) (query : Rel) (arena : store.Store) (defs : Slice eval.Expr) (native : eval.Expr)
    (limit allowance : Usize) (hInv : Inv arena) (hProgram : ProgramAt nm names arena defs P)
    (hQuery : ExprAt nm names arena native query) (hRoom : Room arena (5 * defs.val.length)) :
    context_source.run arena defs native limit allowance ⦃ report next =>
      ReadFrame arena next (5 * defs.val.length) ∧ ReportAt nm P query allowance report ⦄ := by
  unfold context_source.run
  step with prepare_spec nm names hNames P query arena defs native limit hInv hProgram hQuery hRoom
    as ⟨out, next, hFrame, hOut⟩
  cases out with
  | Refused reason =>
    rw [WP.spec_ok]
    exact ⟨hFrame, hOut, Nat.zero_le _, by simp⟩
  | Empty =>
    rw [WP.spec_ok]
    exact ⟨hFrame, hOut, Nat.zero_le _, by simp⟩
  | Graph graph =>
    rw [WP.spec_ok]
    exact ⟨hFrame, hOut, Nat.zero_le _, by simp⟩
  | Pending job =>
    dsimp only
    step with advance_spec nm hNames P query job allowance hOut as ⟨report, hr⟩
    exact ⟨hFrame, hr⟩

end RwLogVerified.ContextSource
