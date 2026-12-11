import RwLogVerified.Eval
import RwLogVerified.WordAutomataRows

/-!
# Verified recognition of a two-state word grammar

The Rust recognizer checks the two source bodies against the exact ranked
binary word syntax before taking the verified finite product path.
-/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.WordPlan

open RwLog.Optimized.WordAutomata (bitSymbol seedClause prefixClause rowBody)
open RwLogVerified.WordAutomataRows (sourceRow)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Interned constructor identifiers correspond to the declared finite
source alphabet in the current encoding. -/
structure SymbolsAt (nm : Option Nat → Sym) (symbols : word_plan.WordSymbols) : Prop where
  nil : nm (some symbols.nil.val) = "nil"
  zero : nm (some symbols.zero.val) = "0"
  one : nm (some symbols.one.val) = "1"

/-- Reading the arena preserves its nodes and tables and spends at most
the stated number of ticks. -/
structure Reads (old next : store.Store) (budget : Nat) : Prop where
  inv : Inv next
  nodes : next.nodes.val = old.nodes.val
  tables : tbl next = tbl old
  ticks : next.ticks.val ≤ old.ticks.val + budget

theorem Reads.refl (arena : store.Store) (hi : Inv arena) (budget : Nat) :
    Reads arena arena budget := ⟨hi, rfl, rfl, by omega⟩

theorem Reads.mono {a b : store.Store} {n m : Nat} (h : Reads a b n) (hm : n ≤ m) :
    Reads a b m := ⟨h.inv, h.nodes, h.tables, h.ticks.trans (by omega)⟩

theorem Reads.trans {a b c : store.Store} {n m : Nat} (h : Reads a b n) (g : Reads b c m) :
    Reads a c (n + m) :=
  ⟨g.inv, g.nodes.trans h.nodes, g.tables.trans h.tables, by have := h.ticks; have := g.ticks; omega⟩

theorem Reads.extends {a b : store.Store} {n : Nat} (h : Reads a b n) : Extends a b :=
  Extends.of_eq h.nodes

theorem Reads.lookup {a b : store.Store} {n : Nat} (h : Reads a b n) (term : store.TermId)
    (node : store.Node) : b.nodes.val[term.val]? = some node ↔ a.nodes.val[term.val]? = some node := by
  rw [h.nodes]

theorem Reads.room {a b : store.Store} {n m : Nat} (h : Reads a b n) (hr : Room a (n + m)) :
    Room b m := by
  simpa using hr.next h.ticks (Nat.le_add_right _ _)

private theorem inspect_spec (arena : store.Store) (term : store.TermId) (hi : Inv arena)
    (hr : Room arena 1) : store.Store.inspect arena term ⦃ node next =>
      node = arena.nodes.val[term.val]? ∧ Reads arena next 1 ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · rename_i hlt
    step with read_spec arena term hi (by scalar_tac) hr as ⟨node, next, hnode, hent⟩
    exact ⟨hnode.symm, ⟨hent.inv, hent.nodes, hent.tbl, hent.ticks.le⟩⟩
  · rename_i hge
    rw [WP.spec_ok]
    exact ⟨(List.getElem?_eq_none (by scalar_tac)).symm, Reads.refl arena hi 1⟩

private theorem variable_zero_spec (arena : store.Store) (term : store.TermId) (hi : Inv arena)
    (hr : Room arena 1) : word_plan.var_zero arena term ⦃ result next =>
      Reads arena next 1 ∧ (result = true ↔ arena.nodes.val[term.val]? = some .V0) ⦄ := by
  unfold word_plan.var_zero
  step with inspect_spec arena term hi hr as ⟨node, next, hnode, hread⟩
  rw [← hnode]
  cases node with
  | none => exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
  | some value => cases value <;> exact (WP.spec_ok _).mpr ⟨hread, by simp⟩

private theorem empty_constraints_spec (arena : store.Store) (term : store.TermId) (hi : Inv arena)
    (hr : Room arena 1) : word_plan.empty_constraints arena term ⦃ result next =>
      Reads arena next 1 ∧ (result = true ↔ arena.nodes.val[term.val]? = some .Nil) ⦄ := by
  unfold word_plan.empty_constraints
  step with inspect_spec arena term hi hr as ⟨node, next, hnode, hread⟩
  rw [← hnode]
  cases node with
  | none => exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
  | some value => cases value <;> exact (WP.spec_ok _).mpr ⟨hread, by simp⟩

private theorem reads_symbol_spec (arena : store.Store) (term : store.TermId) (code : U32)
    (hi : Inv arena) (hr : Room arena 1) : word_plan.reads_symbol arena term code ⦃ result next =>
      Reads arena next 1 ∧ (result = true ↔ arena.nodes.val[term.val]? = some (.Sym code)) ⦄ := by
  unfold word_plan.reads_symbol
  step with inspect_spec arena term hi hr as ⟨node, next, hnode, hread⟩
  rw [← hnode]
  cases node with
  | none => exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
  | some value =>
    cases value
    all_goals try exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
    case Sym symbol => by_cases he : symbol = code <;> simp [he, hread]

private def OnSuccess {α : Type} (contract : α → Prop) : Option α → Prop
  | none => True
  | some result => contract result

private theorem read_seed_spec (arena : store.Store) (nil : U32) (expr : eval.Expr) (source : Rel)
    (hi : Inv arena) (he : ExprAt nm names arena expr source) (hnil : nm (some nil.val) = "nil")
    (hr : Room arena 3) : word_plan.read_seed arena nil expr ⦃ result next =>
      Reads arena next 3 ∧ OnSuccess (fun accepted => source = seedClause accepted) result ⦄ := by
  cases he <;> unfold word_plan.read_seed
  case zero => exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 3, rfl⟩
  all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 3, trivial⟩
  case span value src hs =>
    step with reads_symbol_spec arena value.l nil hi (hr.mono (by decide))
      as ⟨successL, afterL, hL, hsymL⟩
    split
    · rename_i hl
      have hroomL : Room afterL 2 := hL.room hr
      step with reads_symbol_spec afterL value.r nil hL.inv (hroomL.mono (by decide))
        as ⟨successR, afterR, hR, hsymR⟩
      have hLR := hL.trans hR
      split
      · rename_i hr'
        have hroomR : Room afterR 1 := hLR.room hr
        step with empty_constraints_spec afterR value.c hR.inv hroomR
          as ⟨successC, afterC, hC, hsymC⟩
        split
        · rename_i hc
          rw [WP.spec_ok]
          refine ⟨hLR.trans hC, ?_⟩
          have leftEq := hs.l.of_sym (hsymL.mp hl)
          have rightEq := hs.r.of_sym ((hL.lookup _ _).mp (hsymR.mp hr'))
          have nilEq := hs.c.of_nil ((hLR.lookup _ _).mp (hsymC.mp hc))
          have hcEq : src.c = [] := encList_inj _ nilEq
          change RelOf.span src = RelOf.span ⟨.sym "nil", .sym "nil", []⟩
          cases src with
          | mk l r c =>
            simp only [RelOf.span.injEq, Span.mk.injEq]
            rw [hnil] at leftEq rightEq
            exact ⟨leftEq, rightEq, hcEq⟩
        · exact (WP.spec_ok _).mpr ⟨hLR.trans hC, trivial⟩
      · exact (WP.spec_ok _).mpr ⟨hLR.mono (by decide), trivial⟩
    · exact (WP.spec_ok _).mpr ⟨hL.mono (by decide), trivial⟩

private theorem reads_prefix_span_spec (arena : store.Store) (value : span.Span) (source : Span)
    (symbol : U32) (hi : Inv arena) (hs : SpanAt nm arena.nodes.val value source) (hr : Room arena 5) :
    word_plan.reads_prefix_span arena value symbol ⦃ result next => Reads arena next 5 ∧
      (result = true → source = ⟨.var 0, .app (.sym (nm (some symbol.val))) (.var 0), []⟩) ⦄ := by
  unfold word_plan.reads_prefix_span
  step with variable_zero_spec arena value.l hi (hr.mono (by decide)) as ⟨isVar, sL, hL, hvar⟩
  split
  · rename_i hv
    have hrL : Room sL 4 := hL.room hr
    step with empty_constraints_spec sL value.c hL.inv (hrL.mono (by decide))
      as ⟨isEmpty, sC, hC, hempty⟩
    have hLC := hL.trans hC
    split
    · rename_i hc
      have hrC : Room sC 3 := hLC.room hr
      step with inspect_spec sC value.r hC.inv (hrC.mono (by decide)) as ⟨node, sR, hn, hR⟩
      have hLCR := hLC.trans hR
      cases node with
      | none => exact (WP.spec_ok _).mpr ⟨hLCR.mono (by decide), by simp⟩
      | some n =>
        cases n
        all_goals try exact (WP.spec_ok _).mpr ⟨hLCR.mono (by decide), by simp⟩
        case App constructor argument =>
          have hrR : Room sR 2 := hLCR.room hr
          step with reads_symbol_spec sR constructor symbol hR.inv (hrR.mono (by decide))
            as ⟨accepted, sH, hH, hsym⟩
          have hLCRH := hLCR.trans hH
          split
          · rename_i hh
            have hrH : Room sH 1 := hLCRH.room hr
            step with variable_zero_spec sH argument hH.inv hrH as ⟨passed, sA, hA, harg⟩
            refine ⟨hLCRH.trans hA, fun ha => ?_⟩
            have hterm : arena.nodes.val[value.r.val]? = some (.App constructor argument) :=
              (hLC.lookup _ _).mp hn.symm
            have hhead : arena.nodes.val[constructor.val]? = some (.Sym symbol) :=
              (hLCR.lookup _ _).mp (hsym.mp hh)
            have harg' : arena.nodes.val[argument.val]? = some .V0 :=
              (hLCRH.lookup _ _).mp (harg.mp ha)
            have hleft := hs.l.unique (.var (.zero (hvar.mp hv)))
            have hright := hs.r.unique (.app hterm (.sym hhead) (.var (.zero harg')))
            have hnil := hs.c.of_nil ((hL.lookup _ _).mp (hempty.mp hc))
            have hcEq : source.c = [] := encList_inj _ hnil
            cases source with
            | mk l r c =>
              simp only [Span.mk.injEq]
              exact ⟨hleft, hright, hcEq⟩
          · exact (WP.spec_ok _).mpr ⟨hLCRH.mono (by decide), by simp⟩
    · exact (WP.spec_ok _).mpr ⟨hLC.mono (by decide), by simp⟩
  · exact (WP.spec_ok _).mpr ⟨hL.mono (by decide), by simp⟩

private def stateNames (names : Nat → Name) (first second : Usize) (state : Bool) : Name :=
  if state then names second.val else names first.val

private theorem read_prefix_spec (arena : store.Store) (first second : Usize) (symbol : U32)
    (expr : eval.Expr) (source : Rel) (bit : Bool) (hi : Inv arena)
    (he : ExprAt nm names arena expr source) (hsym : nm (some symbol.val) = bitSymbol bit)
    (hr : Room arena 5) : word_plan.read_prefix arena first second symbol expr ⦃ result next =>
      Reads arena next 5 ∧ OnSuccess (fun index => index.val < 2 ∧
        source = prefixClause bit (stateNames names first second (index.val != 0))) result ⦄ := by
  cases he
  all_goals
    first
    | exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 5, trivial⟩
    | unfold word_plan.read_prefix
  case seq hcall hspan =>
    cases hcall
    all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 5, trivial⟩
    case call successor =>
      cases hspan
      all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 5, trivial⟩
      case span original decoded hsp =>
        step with reads_prefix_span_spec arena original decoded symbol hi hsp hr
          as ⟨valid, after, hread, hspan⟩
        split
        · rename_i hv
          have he := hspan hv
          rw [hsym] at he
          split
          · rename_i hfirst
            subst successor
            rw [WP.spec_ok]
            exact ⟨hread, by decide, congrArg (fun s : Span => RelOf.seq (.call (names first.val)) (.span s)) he⟩
          · split
            · rename_i hsecond
              subst successor
              rw [WP.spec_ok]
              exact ⟨hread, by decide, congrArg (fun s : Span => RelOf.seq (.call (names second.val)) (.span s)) he⟩
            · exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
        · exact (WP.spec_ok _).mpr ⟨hread, trivial⟩

private def RowSound (names : Nat → Name) (first second : Usize) (body : Rel)
    (row : word_automata.Row) : Prop :=
  row.zero.val < 2 ∧ row.one.val < 2 ∧ body = rowBody (stateNames names first second) (sourceRow row)

private theorem read_row_spec (arena : store.Store) (first second : Usize) (symbols : word_plan.WordSymbols)
    (expr : eval.Expr) (body : Rel) (hi : Inv arena) (he : ExprAt nm names arena expr body)
    (hs : SymbolsAt nm symbols) (hr : Room arena 13) :
    word_plan.read_row arena first second symbols expr ⦃ result next =>
      Reads arena next 13 ∧ OnSuccess (RowSound names first second body) result ⦄ := by
  cases he <;> unfold word_plan.read_row
  all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 13, trivial⟩
  case or seedExpr casesExpr seedBody caseBody hseed hcases =>
    cases hcases
    all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 13, trivial⟩
    case or zeroExpr oneExpr zeroBody oneBody hzero hone =>
      step with read_seed_spec arena symbols.nil seedExpr seedBody hi hseed hs.nil (hr.mono (by decide))
        as ⟨maybeSeed, afterSeed, hreadSeed, hS⟩
      cases maybeSeed with
      | none => exact (WP.spec_ok _).mpr ⟨hreadSeed.mono (by decide), trivial⟩
      | some accepted =>
        have hrSeed : Room afterSeed 10 := hreadSeed.room hr
        step with read_prefix_spec afterSeed first second symbols.zero zeroExpr zeroBody false
          hreadSeed.inv (hzero.extends hreadSeed.extends) hs.zero (hrSeed.mono (by decide))
          as ⟨maybeZero, afterZero, hreadZero, hZ⟩
        have hreadSZ := hreadSeed.trans hreadZero
        cases maybeZero with
        | none => exact (WP.spec_ok _).mpr ⟨hreadSZ.mono (by decide), trivial⟩
        | some zero =>
          have hrZero : Room afterZero 5 := hreadSZ.room hr
          step with read_prefix_spec afterZero first second symbols.one oneExpr oneBody true
            hreadZero.inv (hone.extends hreadSZ.extends) hs.one hrZero
            as ⟨maybeOne, afterOne, hreadOne, hO⟩
          have hreadSZO := hreadSZ.trans hreadOne
          cases maybeOne with
          | none => exact (WP.spec_ok _).mpr ⟨hreadSZO, trivial⟩
          | some one =>
            rw [WP.spec_ok]
            obtain ⟨hz, hez⟩ := hZ
            obtain ⟨ho, heo⟩ := hO
            refine ⟨hreadSZO, hz, ho, ?_⟩
            change seedBody = seedClause accepted at hS
            rw [hS, hez, heo]
            rfl

private theorem alphabet_spec (symbols : word_plan.WordSymbols) (hs : SymbolsAt nm symbols) :
    word_automata.alphabet symbols.nil symbols.zero symbols.one ⦃ result =>
      result = some ⟨symbols.nil, symbols.zero, symbols.one⟩ ⦄ := by
  have hnz : symbols.nil ≠ symbols.zero := by
    intro he
    have hc := congrArg (fun x : U32 => nm (some x.val)) he
    rw [hs.nil, hs.zero] at hc
    contradiction
  have hno : symbols.nil ≠ symbols.one := by
    intro he
    have hc := congrArg (fun x : U32 => nm (some x.val)) he
    rw [hs.nil, hs.one] at hc
    contradiction
  have hzo : symbols.zero ≠ symbols.one := by
    intro he
    have hc := congrArg (fun x : U32 => nm (some x.val)) he
    rw [hs.zero, hs.one] at hc
    contradiction
  simp [word_automata.alphabet, hnz, hno, hzo]

private theorem stateNames_injective (hnames : Function.Injective names) {first second : Usize}
    (hne : first ≠ second) : Function.Injective (stateNames names first second) := by
  have ha : names first.val ≠ names second.val := by
    intro he
    have hv := hnames he
    exact hne (by scalar_tac)
  intro a b hab
  cases a <;> cases b <;> simp_all [stateNames, eq_comm]

def Decides (P : Program) (query : Rel) : word_plan.Decision → Prop
  | .DecidedEmpty empty => empty = true ↔ P.pairs query = ∅
  | .Unsupported | .CapacityLimit => True

private theorem try_calls_spec (arena : store.Store) (defs : Slice eval.Expr) (P : Program)
    (first second : Usize) (symbols : word_plan.WordSymbols) (budget : Usize)
    (hnames : Function.Injective names) (hi : Inv arena) (hP : ProgramAt nm names arena defs P)
    (hs : SymbolsAt nm symbols) (hr : Room arena 26) :
    word_plan.try_empty arena defs (.And (.Call first) (.Call second)) symbols budget ⦃ result next =>
      Reads arena next 26 ∧ Decides P (.and (.call (names first.val)) (.call (names second.val))) result ⦄ := by
  unfold word_plan.try_empty
  step with alphabet_spec symbols hs as ⟨alphabet, halphabet⟩
  subst alphabet
  dsimp only [Option.isNone, core.option.Option.is_none]
  rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
  split
  · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 26, trivial⟩
  · rename_i hne
    split
    · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 26, trivial⟩
    · rename_i hfirst
      split
      · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 26, trivial⟩
      · rename_i hsecond
        have hfirstBound : first.val < defs.val.length := by scalar_tac
        have hsecondBound : second.val < defs.val.length := by scalar_tac
        step with Slice.index_usize_spec defs first hfirstBound as ⟨e1, he1⟩
        have hbody1Expr : ExprAt nm names arena e1 (P.body (names first.val)) := by
          simpa only [List.getElem?_eq_getElem hfirstBound, ← he1] using hP first.val
        step with read_row_spec arena first second symbols e1 _ hi hbody1Expr hs (hr.mono (by decide))
          as ⟨row1, after1, hread1, hrow1⟩
        cases row1 with
        | none => exact (WP.spec_ok _).mpr ⟨hread1.mono (by decide), trivial⟩
        | some rowL =>
          step with Slice.index_usize_spec defs second hsecondBound as ⟨e2, he2⟩
          have hbody2Expr : ExprAt nm names arena e2 (P.body (names second.val)) := by
            simpa only [List.getElem?_eq_getElem hsecondBound, ← he2] using hP second.val
          step with read_row_spec after1 first second symbols e2 _ hread1.inv
            (hbody2Expr.extends hread1.extends) hs (hread1.room hr)
            as ⟨row2, after2, hread2, hrow2⟩
          have hread := hread1.trans hread2
          cases row2 with
          | none => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
          | some rowR =>
            let rows := (Array.make 2#usize [rowL, rowR]).to_slice
            have hrows : rows.val = [rowL, rowR] := by simp [rows]
            simp only [lift]
            step with WordAutomata.validate_spec 0#usize rows as ⟨outL, hvalL⟩
            cases outL with
            | Err _ => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
            | Ok left =>
              obtain ⟨hleft, hvL⟩ := hvalL
              step with WordAutomata.validate_spec 1#usize rows as ⟨outR, hvalR⟩
              cases outR with
              | Err _ => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
              | Ok right =>
                obtain ⟨hright, hvR⟩ := hvalR
                have hBodies (state : Bool) : P.body (stateNames names first second state) =
                    rowBody (stateNames names first second)
                      (sourceRow (if state then rowR else rowL)) := by
                  have hL : RowSound names first second (P.body (names first.val)) rowL := hrow1
                  have hR : RowSound names first second (P.body (names second.val)) rowR := hrow2
                  cases state
                  · exact hL.2.2
                  · exact hR.2.2
                step with WordAutomataRows.native_source_empty_spec P (stateNames names first second)
                  rowL rowR (stateNames_injective hnames hne) hBodies left right hvL hvR
                  ((congrArg (fun d : word_automata.Dfa => d.rows.val) hleft).trans hrows)
                  ((congrArg (fun d : word_automata.Dfa => d.rows.val) hright).trans hrows)
                  (by simp [hleft]) (by simp [hright]) budget as ⟨result, hexact⟩
                cases result with
                | Err _ => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
                | Ok empty => exact (WP.spec_ok _).mpr ⟨hread, hexact⟩

/-- A decided result has exactly the query's trusted source semantics.
Other outcomes request the general path. Recognition reads at most twenty
six arena nodes and retains the existing table contents. -/
theorem try_empty_spec (arena : store.Store) (defs : Slice eval.Expr) (P : Program)
    (expr : eval.Expr) (query : Rel) (symbols : word_plan.WordSymbols) (budget : Usize)
    (hnames : Function.Injective names) (hi : Inv arena) (hP : ProgramAt nm names arena defs P)
    (he : ExprAt nm names arena expr query) (hs : SymbolsAt nm symbols) (hr : Room arena 26) :
    word_plan.try_empty arena defs expr symbols budget ⦃ result next =>
      Reads arena next 26 ∧ Decides P query result ⦄ := by
  cases he
  case' and hL hR =>
    cases hL
    case' call first =>
      cases hR
      case call second => exact try_calls_spec arena defs P first second symbols budget hnames hi hP hs hr
  all_goals
    unfold word_plan.try_empty
    step with alphabet_spec symbols hs as ⟨alphabet, halphabet⟩
    subst alphabet
    exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 26, trivial⟩

end RwLogVerified.WordPlan
