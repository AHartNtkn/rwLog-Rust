import RwLogVerified.ContextSource.Model

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_core RwLog

namespace RwLogVerified.ContextSource

open RwLog.Optimized.ContextSource (identitySpan wrapperSpan)

def ReadRow (nm : Option Nat → Sym) (names : Nat → Name) (source : Rel) :
    Option context_grammar.Rule → Prop
  | none => True
  | some row => SourceRow nm names row source

theorem span_rule_spec (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (value : span.Span) (source : Span) (hSpan : SpanAt nm arena.nodes.val value source)
    (hInv : Inv arena) (hRoom : Room arena 5) :
    context_source.span_rule arena value ⦃ row out =>
      ReadFrame arena out 5 ∧ ReadRow nm names (.span source) row ⦄ := by
  have nextRead (t : store.Store) (used : Nat) (hFrame : ReadFrame arena t used) (hCap : used + 1 ≤ 5)
      (term : store.TermId) : store.Store.inspect t term ⦃ observed next =>
        observed = arena.nodes.val[term.val]? ∧ ReadFrame arena next (used + 1) ⦄ := by
    refine WP.spec_mono (inspect_spec t term hFrame.inv (hFrame.room (hRoom.mono hCap))) ?_
    rintro ⟨observed, next⟩ ⟨hn, hNext⟩
    exact ⟨by simpa only [hFrame.nodes] using hn, hFrame.trans hNext⟩
  unfold context_source.span_rule
  step with nextRead arena 0 (ReadFrame.refl hInv 0) (by decide) value.c as ⟨c, a1, hc, h1⟩
  cases c with
  | none =>
    rw [WP.spec_ok]
    exact ⟨h1.weaken (by decide), trivial⟩
  | some c =>
    cases c <;> dsimp only
    all_goals try (rw [WP.spec_ok]; exact ⟨h1.weaken (by decide), trivial⟩)
    case Nil =>
      have hcNil : source.c = [] := encList_of_not_app hSpan.c hc.symm (by simp)
      step with nextRead a1 1 h1 (by decide) value.l as ⟨l, a2, hl, h2⟩
      cases l with
      | none =>
        rw [WP.spec_ok]
        exact ⟨h2.weaken (by decide), trivial⟩
      | some l =>
        cases l <;> dsimp only
        all_goals try (rw [WP.spec_ok]; exact ⟨h2.weaken (by decide), trivial⟩)
        case V0 =>
          have hx : source.l = .var 0 := hSpan.l.unique (.var (.zero hl.symm))
          step with nextRead a2 2 h2 (by decide) value.r as ⟨r, a3, hr, h3⟩
          cases r with
          | none =>
            rw [WP.spec_ok]
            exact ⟨h3.weaken (by decide), trivial⟩
          | some r =>
            cases r <;> dsimp only
            all_goals try (rw [WP.spec_ok]; exact ⟨h3.weaken (by decide), trivial⟩)
            case V0 =>
              have hy : source.r = .var 0 := hSpan.r.unique (.var (.zero hr.symm))
              have hSource : source = identitySpan := by
                cases source
                simp_all [identitySpan]
              rw [WP.spec_ok, hSource]
              exact ⟨h3.weaken (by decide), SourceRow.identity⟩
            case App head tail =>
              step with nextRead a3 3 h3 (by decide) head as ⟨f, a4, hf, h4⟩
              cases f with
              | none =>
                rw [WP.spec_ok]
                exact ⟨h4.weaken (by decide), trivial⟩
              | some f =>
                cases f <;> dsimp only
                all_goals try (rw [WP.spec_ok]; exact ⟨h4.weaken (by decide), trivial⟩)
                case Sym symbol =>
                  step with nextRead a4 4 h4 (by decide) tail as ⟨v, a5, hv, h5⟩
                  cases v with
                  | none =>
                    rw [WP.spec_ok]
                    exact ⟨h5, trivial⟩
                  | some v =>
                    cases v <;> dsimp only
                    all_goals try (rw [WP.spec_ok]; exact ⟨h5, trivial⟩)
                    case V0 =>
                      have hy : source.r = .app (.sym (nm (some symbol.val))) (.var 0) :=
                        hSpan.r.unique (.app hr.symm (.sym hf.symm) (.var (.zero hv.symm)))
                      have hSource : source = wrapperSpan (nm (some symbol.val)) := by
                        cases source
                        simp_all [wrapperSpan]
                      have hSpace : (Vec.new U32).val.length < Usize.max := by
                        change 0 < Usize.max
                        scalar_tac
                      step with Vec.push_spec (Vec.new U32) symbol hSpace as ⟨out, hOut⟩
                      rw [hSource]
                      exact ⟨h5, SourceRow.wrapper symbol out (by simpa [Vec.new] using hOut)⟩

theorem source_row_spec (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (definition : eval.Expr) (source : Rel) (hSource : ExprAt nm names arena definition source)
    (hInv : Inv arena) (hRoom : Room arena 5) :
    context_source.source_row arena definition ⦃ row out =>
      ReadFrame arena out 5 ∧ ReadRow nm names source row ⦄ := by
  unfold context_source.source_row
  cases hSource <;> dsimp only
  all_goals try (rw [WP.spec_ok]; exact ⟨ReadFrame.refl hInv 5, trivial⟩)
  case span h =>
    exact span_rule_spec nm names arena _ _ h hInv hRoom
  case seq left right =>
    cases left <;> dsimp only
    all_goals try (rw [WP.spec_ok]; exact ⟨ReadFrame.refl hInv 5, trivial⟩)
    case call inner =>
      cases right <;> dsimp only
      all_goals try (rw [WP.spec_ok]; exact ⟨ReadFrame.refl hInv 5, trivial⟩)
      case call outer =>
        rw [WP.spec_ok]
        exact ⟨ReadFrame.refl hInv 5, SourceRow.compose inner outer⟩

abbrev ReadState := store.Store × Vec context_grammar.Rule × Usize

structure Reading (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (start : store.Store)
    (defs : Slice eval.Expr) (state : ReadState) : Prop where
  cursor : state.2.2.val ≤ defs.val.length
  coverage : state.2.1.val.length = state.2.2.val
  frame : ReadFrame start state.1 (5 * state.2.2.val)
  source : RowsSource nm names P state.2.1.val

theorem read_rows_spec (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (arena : store.Store)
    (defs : Slice eval.Expr) (hProgram : ProgramAt nm names arena defs P)
    (hInv : Inv arena) (hRoom : Room arena (5 * defs.val.length)) :
    context_source.read_rows arena defs ⦃ out next =>
      ReadFrame arena next (5 * defs.val.length) ∧
        (∀ rows : Vec context_grammar.Rule, out = some rows →
          rows.val.length = defs.val.length ∧ RowsSource nm names P rows.val) ⦄ := by
  unfold context_source.read_rows context_source.read_rows_loop
  apply loop.spec_decr_nat (fun (state : ReadState) => defs.val.length - state.2.2.val)
    (Reading nm names P arena defs)
  · rintro ⟨state, rows, cursor⟩ ⟨hCursor, hCoverage, hFrame, hSource⟩
    unfold context_source.read_rows_loop.body
    dsimp only at hCursor hCoverage hFrame hSource ⊢
    split
    · have hi : cursor.val < defs.val.length := by scalar_tac
      step with Slice.index_usize_spec defs cursor hi as ⟨body, hBody⟩
      have hAt : ExprAt nm names state body (P.body (names cursor.val)) := by
        have hPrior := hProgram cursor.val
        rw [List.getElem?_eq_getElem hi, ← hBody] at hPrior
        exact hPrior.extends (Extends.of_eq (congrArg Vec.val hFrame.nodes))
      have hBound : 5 * cursor.val + 5 ≤ 5 * defs.val.length := by omega
      step with source_row_spec nm names state body _ hAt hFrame.inv
        (hFrame.room (hRoom.mono hBound)) as ⟨result, next, hRead, hRow⟩
      have hAfter := hFrame.trans hRead
      cases result with
      | none =>
        rw [WP.spec_ok]
        exact ⟨hAfter.weaken hBound, by simp⟩
      | some row =>
        dsimp only
        have hspace : rows.val.length < Usize.max := by
          rw [hCoverage]
          exact hi.trans_le defs.property
        step with Vec.push_spec rows row hspace as ⟨more, hMore⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨index, hIndex⟩
        refine ⟨⟨?_, by simp [hMore, hCoverage, hIndex], ?_, ?_⟩, ?_⟩
        · change index.val ≤ defs.val.length
          omega
        · simpa only [hIndex, Nat.mul_add, Nat.mul_one] using hAfter
        · rw [hMore]
          exact hSource.append (hCoverage.symm ▸ hRow)
        · omega
    · have he : cursor.val = defs.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨he ▸ hFrame, by rintro actual ⟨rfl⟩; exact ⟨hCoverage.trans he, hSource⟩⟩
  · exact ⟨Nat.zero_le _, rfl, ReadFrame.refl hInv 0, RowsSource.empty nm names P⟩

end RwLogVerified.ContextSource
