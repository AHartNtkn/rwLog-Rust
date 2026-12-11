import RwLogVerified.WordTransducerNative
import RwLogVerified.WordGrammarNative
import RwLogVerified.RootBoundary

/-!
# Native checked source recognition for ordered transducers

The native plan checks the selected transformation bodies and the ordered
word grammar. The source query composes the transformation with the converse
of the grammar, retaining nil as the result of each accepted preimage member.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog RwLog.Optimized

namespace RwLogVerified.WordPreimagePlan

open RwLog.Optimized.WordAutomata (bitSymbol encode language)
open RwLog.Optimized.WordTransducer (Machine wrap emitClause terminalClause edgeClause)
open WordPlan (Reads SymbolsAt reads_symbol_spec variable_zero_spec empty_constraints_spec)
open RootBoundary (inspect_spec)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private abbrev symbolCode (symbols : word_plan.WordSymbols) (bit : Bool) : U32 :=
  if bit then symbols.one else symbols.zero

private theorem symbolCode_eq (symbols : word_plan.WordSymbols) (hs : SymbolsAt nm symbols)
    (bit : Bool) : nm (some (symbolCode symbols bit).val) = bitSymbol bit := by
  cases bit
  · exact hs.zero
  · exact hs.one

private theorem wrap_append (left right : List Bool) (tail : Pat) :
    wrap (left ++ right) tail = wrap left (wrap right tail) := by
  induction left with
  | nil => rfl
  | cons bit rest ih => simp only [List.cons_append, wrap, ih]

def wrapBudget (bits : List Bool) : Nat := 2 * bits.length + 1
def emitBudget (bits : List Bool) : Nat := 2 + wrapBudget bits
def terminalBudget (suffix : Option (Vec Bool)) : Nat :=
  match suffix with
  | none => 0
  | some bits => 2 + wrapBudget bits.val
def edgeBudget (bits : List Bool) : Nat := 5 + emitBudget bits
def bodyBudget (row : word_transducer.Row) : Nat :=
  terminalBudget row.finish + edgeBudget row.zero.output.val + edgeBudget row.one.output.val

/-- The source scan charges only inspections of its bounded hint words
and of the selected word-grammar rows. -/
def planBudget (config : word_preimage_plan.Config) : Nat :=
  (config.transducer_rows.val.head?.map bodyBudget).getD 0 +
    13 * config.output_states.val.length

private theorem Reads.ofKept {a b : store.Store} (h : Kept a b 1) : Reads a b 1 :=
  ⟨h.inv, h.nodes, h.tbl, h.ticks.le⟩

private theorem matches_wrap_spec (arena : store.Store) (term tail : store.TermId)
    (bits : Slice Bool) (symbols : word_plan.WordSymbols) (p base : Pat)
    (hi : Inv arena) (hs : SymbolsAt nm symbols)
    (hp : Repr nm arena.nodes.val term.val p) (hb : Repr nm arena.nodes.val tail.val base)
    (hr : Room arena (wrapBudget bits.val)) :
    word_preimage_plan.matches_wrap arena term tail bits symbols ⦃ result out =>
      Reads arena out (wrapBudget bits.val) ∧ (result = true → p = wrap bits.val base) ⦄ := by
  unfold word_preimage_plan.matches_wrap word_preimage_plan.matches_wrap_loop
  apply loop.spec_decr_nat (fun state : store.Store × store.TermId × Usize => bits.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ bits.val.length ∧ Reads arena state.1 (2 * state.2.2.val) ∧
      ∃ rest, Repr nm arena.nodes.val state.2.1.val rest ∧ p = wrap (bits.val.take state.2.2.val) rest)
  · rintro ⟨current, term, cursor⟩ ⟨hc, hread, rest, hre, hpref⟩
    unfold word_preimage_plan.matches_wrap_loop.body
    dsimp only at hc hread hre hpref ⊢
    split
    · rename_i hlt
      have hi : cursor.val < bits.val.length := by scalar_tac
      have hroom : Room current 2 := hread.room (hr.mono (by unfold wrapBudget; omega))
      step with inspect_spec current term hread.inv (hroom.mono (by decide))
        as ⟨node, a1, hn, h1⟩
      have hscan := hread.trans h1
      have failed : Reads arena a1 (wrapBudget bits.val) ∧
          ((false : Bool) = true → p = wrap bits.val base) :=
        ⟨hscan.mono (by unfold wrapBudget; omega), by simp⟩
      cases node with
      | none => exact (WP.spec_ok _).mpr failed
      | some node =>
        cases node <;> try exact (WP.spec_ok _).mpr failed
        case App head arg =>
          have hraw : arena.nodes.val[term.val]? = some (.App head arg) :=
            (hread.lookup _ _).mp hn.symm
          obtain ⟨headPat, argPat, rfl, hhead, harg⟩ := hre.of_app hraw
          step with Slice.index_usize_spec bits cursor hi as ⟨bit, hbit⟩
          have hcode : (if bit then ok symbols.one else ok symbols.zero) ⦃ code =>
              code = symbolCode symbols bit ⦄ := by
            cases bit <;> exact (WP.spec_ok _).mpr rfl
          step with hcode as ⟨code, hcode'⟩
          subst code
          have hroom2 : Room a1 1 := h1.room hroom
          step with reads_symbol_spec a1 head (symbolCode symbols bit) h1.inv hroom2
            as ⟨okHead, a2, h2, hh⟩
          have hscan' := hscan.trans h2
          split
          · rename_i hok
            have hh' := hhead.of_sym ((hscan.lookup _ _).mp (hh.mp hok))
            rw [symbolCode_eq symbols hs] at hh'
            step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, he⟩
            have hn : next.val = cursor.val + 1 := by scalar_tac
            refine ⟨by omega, hscan'.mono (by omega), ⟨argPat, harg, ?_⟩, by omega⟩
            rw [hn, List.take_succ_eq_append_getElem hi, ← hbit, wrap_append]
            simpa only [wrap, hh'] using hpref
          · exact (WP.spec_ok _).mpr ⟨hscan'.mono (by unfold wrapBudget; omega), by simp⟩
    · rename_i hge
      have he : cursor.val = bits.val.length := by scalar_tac
      have hroom : Room current 1 := hread.room (hr.mono (by unfold wrapBudget; omega))
      step with same_spec current term tail hread.inv hroom as ⟨same, out, heq, hkeep⟩
      have hscan := hread.trans (Reads.ofKept hkeep)
      refine ⟨hscan.mono (by unfold wrapBudget; omega), fun h => ?_⟩
      have hSame : term.val = tail.val := by simpa [heq] using h
      rw [hSame] at hre
      rw [he, List.take_length, hre.unique hb] at hpref
      exact hpref
  · exact ⟨by simp, Reads.refl arena hi _, p, hp, rfl⟩

private theorem matches_emit_spec (arena : store.Store) (value : span.Span) (bits : Slice Bool)
    (symbols : word_plan.WordSymbols) (source : Span) (hi : Inv arena)
    (hs : SymbolsAt nm symbols) (he : SpanAt nm arena.nodes.val value source) (hr : Room arena (emitBudget bits.val)) :
    word_preimage_plan.matches_emit arena value bits symbols ⦃ result next =>
      Reads arena next (emitBudget bits.val) ∧
        (result = true → RelOf.span source = emitClause bits.val) ⦄ := by
  unfold word_preimage_plan.matches_emit
  step with variable_zero_spec arena value.l hi (hr.mono (by unfold emitBudget; omega)) as ⟨isVar, a1, h1, hv⟩
  split
  · rename_i hvar
    have hroom : Room a1 1 := h1.room (hr.mono (by unfold emitBudget; omega))
    step with empty_constraints_spec a1 value.c h1.inv hroom as ⟨isEmpty, a2, h2, hc⟩
    have h12 := h1.trans h2
    split
    · rename_i hempty
      have hroom' : Room a2 (wrapBudget bits.val) := h12.room hr
      refine WP.spec_mono (matches_wrap_spec a2 value.r value.l bits symbols source.r source.l h2.inv hs
        (h12.extends.repr he.r) (h12.extends.repr he.l) hroom') ?_
      rintro ⟨result, next⟩ ⟨h3, hwrap⟩
      refine ⟨h12.trans h3, fun hok => ?_⟩
      have hl := he.l.unique (.var (.zero (hv.mp hvar)))
      have hr' := hwrap hok
      have hc' : source.c = [] := encList_inj _ (he.c.of_nil ((h1.lookup _ _).mp (hc.mp hempty)))
      cases source
      simp only [emitClause, RelOf.rw, RelOf.span.injEq, Span.mk.injEq]
      exact ⟨hl, hr'.trans (congrArg (wrap _) hl), hc'⟩
    · exact (WP.spec_ok _).mpr ⟨h12.mono (by unfold emitBudget; omega), by simp⟩
  · exact (WP.spec_ok _).mpr ⟨h1.mono (by unfold emitBudget; omega), by simp⟩

private theorem matches_terminal_spec (arena : store.Store) (clause : eval.Expr)
    (suffix : Option (Vec Bool)) (symbols : word_plan.WordSymbols) (source : Rel)
    (hi : Inv arena) (hs : SymbolsAt nm symbols) (he : ExprAt nm names arena clause source)
    (hr : Room arena (terminalBudget suffix)) :
    word_preimage_plan.matches_terminal arena clause suffix symbols ⦃ result next =>
      Reads arena next (terminalBudget suffix) ∧
        (result = true → source = terminalClause (suffix.map Vec.val)) ⦄ := by
  unfold word_preimage_plan.matches_terminal
  cases suffix with
  | none =>
    cases he <;> exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, by simp [terminalClause]⟩
  | some bits =>
    cases he <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, by simp⟩
    case span value src hspan =>
      step with reads_symbol_spec arena value.l symbols.nil hi (hr.mono (by simp only [terminalBudget]; omega))
        as ⟨isNil, a1, h1, hn⟩
      split
      · rename_i hn'
        have hroom : Room a1 1 := h1.room (hr.mono (by simp only [terminalBudget]; omega))
        step with empty_constraints_spec a1 value.c h1.inv hroom as ⟨isEmpty, a2, h2, hc⟩
        have h12 := h1.trans h2
        split
        · rename_i he'
          have hbits : bits.deref.val = bits.val := by simp [Vec.deref]
          have hroom' : Room a2 (wrapBudget bits.deref.val) := by
            rw [hbits]
            exact h12.room hr
          refine WP.spec_mono (matches_wrap_spec a2 value.r value.l bits.deref symbols src.r src.l h2.inv
            hs (h12.extends.repr hspan.r) (h12.extends.repr hspan.l) hroom') ?_
          rintro ⟨result, out⟩ ⟨h3, hwrap⟩
          have htotal := h12.trans h3
          rw [hbits] at htotal hwrap
          refine ⟨htotal, fun hok => ?_⟩
          have hl := hspan.l.of_sym (hn.mp hn')
          have hr' := hwrap hok
          have hc' : src.c = [] := encList_inj _ (hspan.c.of_nil ((h1.lookup _ _).mp (hc.mp he')))
          rw [hs.nil] at hl
          cases src
          simp only [Option.map_some, terminalClause, RelOf.rw, RelOf.span.injEq, Span.mk.injEq]
          exact ⟨hl, hr'.trans (congrArg (wrap _) hl), hc'⟩
        · exact (WP.spec_ok _).mpr ⟨h12.mono (by simp only [terminalBudget]; omega), by simp⟩
      · exact (WP.spec_ok _).mpr ⟨h1.mono (by simp only [terminalBudget]; omega), by simp⟩

private theorem matches_edge_spec (arena : store.Store) (clause : eval.Expr) (input : Bool)
    (output : Slice Bool) (start : Usize) (symbols : word_plan.WordSymbols) (source : Rel)
    (hi : Inv arena) (hs : SymbolsAt nm symbols) (hq : ExprAt nm names arena clause source)
    (hr : Room arena (edgeBudget output.val)) :
    word_preimage_plan.matches_edge arena clause (symbolCode symbols input) output start symbols ⦃ result next =>
      Reads arena next (edgeBudget output.val) ∧
        (result = true → source = edgeClause input output.val (names start.val)) ⦄ := by
  have unsupported (source : Rel) : Reads arena arena (edgeBudget output.val) ∧
      ((false : Bool) = true → source = edgeClause input output.val (names start.val)) :=
    ⟨Reads.refl _ hi _, by simp⟩
  unfold word_preimage_plan.matches_edge
  cases hq <;> try exact (WP.spec_ok _).mpr (unsupported _)
  case seq hunpack htail =>
    cases hunpack <;> try exact (WP.spec_ok _).mpr (unsupported _)
    case conv hprefix =>
      cases hprefix <;> try exact (WP.spec_ok _).mpr (unsupported _)
      case span hspan =>
        cases htail <;> try exact (WP.spec_ok _).mpr (unsupported _)
        case seq hcall hemit =>
          cases hcall <;> try exact (WP.spec_ok _).mpr (unsupported _)
          case call called =>
            cases hemit <;> try exact (WP.spec_ok _).mpr (unsupported _)
            case span hresult =>
              dsimp only
              split
              · rename_i heq
                have hname : called = start := by scalar_tac
                subst called
                step with WordPlan.reads_prefix_span_spec arena _ _ (symbolCode symbols input)
                  hi hspan (hr.mono (by unfold edgeBudget; omega)) as ⟨prefixOk, a1, h1, hpred⟩
                split
                · rename_i hok
                  have hroom : Room a1 (emitBudget output.val) := h1.room hr
                  refine WP.spec_mono (matches_emit_spec a1 _ output symbols _ h1.inv hs
                    (hresult.extends h1.extends) hroom) ?_
                  rintro ⟨result, after⟩ ⟨hread, hemit⟩
                  refine ⟨h1.trans hread, fun htrue => ?_⟩
                  have hp := hpred hok
                  rw [symbolCode_eq symbols hs] at hp
                  unfold edgeClause
                  rw [hp, hemit htrue]
                  rfl
                · exact (WP.spec_ok _).mpr ⟨h1.mono (by unfold edgeBudget; omega), by simp⟩
              · exact (WP.spec_ok _).mpr (unsupported _)

def canonicalBodyAt (zeroName oneName : Name) (row : word_transducer.Row) : Rel :=
  .or (terminalClause (row.finish.map Vec.val))
    (.or (edgeClause false row.zero.output.val zeroName) (edgeClause true row.one.output.val oneName))

private def canonicalBody (targetName : Name) (row : word_transducer.Row) : Rel :=
  canonicalBodyAt targetName targetName row

theorem matches_body_at_spec (arena : store.Store) (expr : eval.Expr)
    (zeroTarget oneTarget : Usize) (row : word_transducer.Row)
    (symbols : word_plan.WordSymbols) (body : Rel)
    (hi : Inv arena) (hs : SymbolsAt nm symbols) (he : ExprAt nm names arena expr body)
    (hr : Room arena (bodyBudget row)) :
    word_preimage_plan.matches_body_at arena expr zeroTarget oneTarget row symbols ⦃ result next =>
      Reads arena next (bodyBudget row) ∧
        (result = true → body = canonicalBodyAt (names zeroTarget.val) (names oneTarget.val) row) ⦄ := by
  have unsupported (source : Rel) : Reads arena arena (bodyBudget row) ∧
      ((false : Bool) = true → source = canonicalBodyAt (names zeroTarget.val) (names oneTarget.val) row) :=
    ⟨Reads.refl _ hi _, by simp⟩
  unfold word_preimage_plan.matches_body_at
  cases he <;> try exact (WP.spec_ok _).mpr (unsupported _)
  case or hterm hrest =>
    cases hrest <;> try exact (WP.spec_ok _).mpr (unsupported _)
    case or hzero hone =>
      step with matches_terminal_spec arena _ row.finish symbols _ hi hs hterm
        (hr.mono (by unfold bodyBudget; omega)) as ⟨okTerm, a1, h1, hterm'⟩
      split
      · rename_i hokT
        have hroom1 : Room a1 (edgeBudget row.zero.output.val) :=
          h1.room (hr.mono (by unfold bodyBudget; omega))
        have hzeroBits : row.zero.output.deref.val = row.zero.output.val := by simp [Vec.deref]
        have hroomZ : Room a1 (edgeBudget row.zero.output.deref.val) := by rw [hzeroBits]; exact hroom1
        have readZero := matches_edge_spec a1 _ false row.zero.output.deref zeroTarget symbols _ h1.inv hs
          (hzero.extends h1.extends) hroomZ
        change WP.spec (word_preimage_plan.matches_edge a1 _ symbols.zero row.zero.output.deref zeroTarget symbols)
          _ at readZero
        step with readZero as ⟨okZero, a2, h2, hzero'⟩
        rw [hzeroBits] at h2 hzero'
        have h12 := h1.trans h2
        split
        · rename_i hokZ
          have hroom2 : Room a2 (edgeBudget row.one.output.val) := h12.room hr
          have honeBits : row.one.output.deref.val = row.one.output.val := by simp [Vec.deref]
          have hroomO : Room a2 (edgeBudget row.one.output.deref.val) := by rw [honeBits]; exact hroom2
          have readOne := matches_edge_spec a2 _ true row.one.output.deref oneTarget symbols _ h2.inv hs
            (hone.extends h12.extends) hroomO
          change WP.spec (word_preimage_plan.matches_edge a2 _ symbols.one row.one.output.deref oneTarget symbols)
            _ at readOne
          refine WP.spec_mono readOne ?_
          rintro ⟨result, after⟩ ⟨h3, hone'⟩
          rw [honeBits] at h3 hone'
          refine ⟨h12.trans h3, fun hok => ?_⟩
          rw [hterm' hokT, hzero' hokZ, hone' hok]
          rfl
        · exact (WP.spec_ok _).mpr ⟨h12.mono (Nat.le_add_right _ _), by simp⟩
      · exact (WP.spec_ok _).mpr ⟨h1.mono (by unfold bodyBudget; omega), by simp⟩

/-- Keep the transformer's input endpoint, and require its output to
belong to the designated word generator. -/
def queryShape (transform filter : Name) : Rel :=
  .seq (.call transform) (.conv (.call filter))

private theorem canonical_binding (product : WordTransducerNative.Product)
    (hv : WordTransducerNative.Valid product) (P : Program) (transform : Name)
    (row : word_transducer.Row) (hsize : product.rows.val.length = 1)
    (hrow : product.rows.val[0]? = some row)
    (hbody : P.body transform = canonicalBody transform row) :
    ∃ labels : WordTransducerNative.SourceState product ↪ Name,
      labels (WordTransducerNative.sourceModel product hv).start = transform ∧
      WordTransducer.check P (WordTransducerNative.sourceModel product hv) labels = true := by
  let labels : WordTransducerNative.SourceState product ↪ Name :=
    ⟨fun _ => transform, by
      intro left right _
      apply Fin.ext
      have hleft := left.isLt
      have hright := right.isLt
      omega⟩
  refine ⟨labels, rfl, WordTransducer.check_correct.mpr ?_⟩
  intro state
  have hzero : state.val = 0 := by
    have hlt := state.isLt
    omega
  have hget : product.rows.val[state.val]'state.isLt = row := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem state.isLt, hzero, hrow]
  have hf : (WordTransducerNative.sourceModel product hv).finish state = row.finish.map Vec.val := by
    change (product.rows.val[state.val]'state.isLt).finish.map Vec.val = _
    rw [hget]
  have hz : ((WordTransducerNative.sourceModel product hv).edge state false).output = row.zero.output.val := by
    change (product.rows.val[state.val]'state.isLt).zero.output.val = _
    rw [hget]
  have ho : ((WordTransducerNative.sourceModel product hv).edge state true).output = row.one.output.val := by
    change (product.rows.val[state.val]'state.isLt).one.output.val = _
    rw [hget]
  change P.body transform = _
  rw [hbody]
  simp only [canonicalBody, canonicalBodyAt, Machine.body, hf, hz, ho, labels]
  rfl

private theorem query_empty_iff {S T : Type} (P : Program) (transform filter : Name)
    (m : Machine S) (output : RwLog.Optimized.WordAutomata.DFA T)
    (htransform : P.pairs (.call transform) = m.language m.start)
    (hfilter : P.pairs (.call filter) = language output output.start) :
    P.pairs (queryShape transform filter) = ∅ ↔
      ¬ ∃ input emitted, m.run m.start input = some emitted ∧ output.accepts emitted = true := by
  change (P.pairs (.call transform)).comp (P.pairs (.call filter)).inv = ∅ ↔ _
  rw [htransform, hfilter]
  constructor
  · intro hempty
    rintro ⟨input, emitted, hr, ha⟩
    have hmember : (encode input, encode []) ∈
        (m.language m.start).comp (language output output.start).inv :=
      ⟨encode emitted, ⟨input, emitted, rfl, rfl, hr⟩, ⟨emitted, rfl, rfl, ha⟩⟩
    rw [hempty] at hmember
    exact hmember
  · intro hno
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro pair hp
    obtain ⟨mid, ⟨input, transformed, _, hmid, hrun⟩, wanted, _, hwanted, haccept⟩ := hp
    have he : transformed = wanted := RwLog.Optimized.WordAutomata.encode_injective (hmid.symm.trans hwanted)
    subst wanted
    exact hno ⟨input, transformed, hrun, haccept⟩

def Decides (P : Program) (q : Rel) : word_preimage_plan.Decision → Prop
  | .DecidedEmpty empty => empty = true ↔ P.pairs q = ∅
  | .Unsupported | .RowLimit | .Capacity _ | .WorkLimit => True

/-- A selected start name and native row table agree with the source
independently of the output automaton used for a particular restriction. -/
def SourceAt (P : Program) (transform : Name) (rows : Slice word_transducer.Row) (start : Usize) : Prop :=
  ∀ (output : WordAutomata.RustDfa) (hv : WordTransducerNative.Valid ⟨rows, start, output⟩),
    ∃ labels : WordTransducerNative.SourceState ⟨rows, start, output⟩ ↪ Name,
      labels (WordTransducerNative.sourceModel ⟨rows, start, output⟩ hv).start = transform ∧
        WordTransducer.check P (WordTransducerNative.sourceModel ⟨rows, start, output⟩ hv) labels = true

private theorem finish_preimage_spec (arena : store.Store) (definitions : Slice eval.Expr)
    (P : Program) (transform filter start : Usize) (config : word_preimage_plan.Config)
    (outputLimit : Usize) (hi : Inv arena)
    (hp : ProgramAt nm names arena definitions P) (hnames : Function.Injective names)
    (hs : SymbolsAt nm config.symbols) (hr : Room arena (13 * config.output_states.val.length))
    (hsource : SourceAt P (names transform.val) config.transducer_rows start) :
    word_preimage_plan.finish_preimage arena definitions start filter config outputLimit ⦃ result next =>
      Reads arena next (13 * config.output_states.val.length) ∧
        Decides P (queryShape (names transform.val) (names filter.val)) result ⦄ := by
  unfold word_preimage_plan.finish_preimage
  step with WordGrammarNative.try_dfa_spec arena definitions P filter config.output_states config.symbols
    outputLimit hnames hi hp hs hr as ⟨scanned, next, hread, hdfa⟩
  cases scanned with
  | Unsupported | StateLimit => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
  | Exact outputStart rows =>
    step with WordTransducerNative.compile_spec start config.transducer_rows outputStart rows.deref
      config.row_limit as ⟨compiled, hcompiled⟩
    cases compiled with
    | InvalidTransducer | InvalidOutput | RowLimit => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
    | Complete product =>
      obtain ⟨_, hrows, hstart, houtput, hv⟩ := hcompiled
      have hproduct : product = ⟨config.transducer_rows, start, ⟨rows.deref, outputStart⟩⟩ := by
        cases product
        simp only [word_transducer.Preimage.mk.injEq]
        exact ⟨hrows, hstart, houtput⟩
      subst product
      obtain ⟨labels, hlabel, hcheck⟩ := hsource _ hv
      let machine := WordTransducerNative.sourceModel _ hv
      let output := WordTransducerNative.outputModel _ hv
      have htransSem : P.pairs (.call (names transform.val)) = machine.language machine.start := by
        rw [← hlabel]
        exact machine.pairs_body labels labels.injective P P.sorts.interp
          (WordTransducer.check_correct.mp hcheck) machine.start
      have hfilterSem : P.pairs (.call (names filter.val)) = language output output.start :=
        hdfa.exact
      have heq := query_empty_iff P (names transform.val) (names filter.val) machine output
        htransSem hfilterSem
      step with WordTransducerNative.is_empty_preimage_spec _ hv config.pair_limit config.emitted_limit
        as ⟨decision, hdecision⟩
      cases decision with
      | Capacity _ | WorkLimit => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
      | Decided _ _ _ => exact (WP.spec_ok _).mpr ⟨hread, hdecision.1.trans heq.symm⟩

private theorem run_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (transform filter : Usize) (config : word_preimage_plan.Config)
    (hi : Inv arena) (hp : ProgramAt nm names arena definitions P) (hnames : Function.Injective names)
    (hs : SymbolsAt nm config.symbols) (hr : Room arena (planBudget config)) :
    word_preimage_plan.run arena definitions transform filter config ⦃ result next =>
      Reads arena next (planBudget config) ∧
        Decides P (queryShape (names transform.val) (names filter.val)) result ⦄ := by
  have refused (r : word_preimage_plan.Decision) (h : Decides P (queryShape (names transform.val) (names filter.val)) r) :
      Reads arena arena (planBudget config) ∧ Decides P (queryShape (names transform.val) (names filter.val)) r :=
    ⟨Reads.refl _ hi _, h⟩
  unfold word_preimage_plan.run
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (refused _ trivial)
  · rename_i hlimit
    split
    · exact (WP.spec_ok _).mpr (refused _ trivial)
    · rename_i hsize
      have hlen : config.transducer_rows.val.length = 1 := by scalar_tac
      split
      · exact (WP.spec_ok _).mpr (refused _ trivial)
      · rename_i htransform
        have hb : transform.val < definitions.val.length := by scalar_tac
        step with Slice.index_usize_spec definitions transform hb as ⟨body, hbody⟩
        have hzero : (0#usize).val < config.transducer_rows.val.length := by simp [hlen]
        step with Slice.index_usize_spec config.transducer_rows 0#usize hzero as ⟨row, hrow⟩
        have hrow' : config.transducer_rows.val[0]? = some row := by
          change config.transducer_rows.val[(0#usize).val]? = some row
          exact (List.getElem?_eq_getElem hzero).trans (congrArg some hrow.symm)
        have hbudget : planBudget config = bodyBudget row + 13 * config.output_states.val.length := by
          unfold planBudget
          have hh : config.transducer_rows.val.head? = some row := by
            rwa [List.head?_eq_getElem?]
          rw [hh]
          rfl
        have hrepr := hp transform.val
        rw [List.getElem?_eq_getElem hb, ← hbody] at hrepr
        have hroomFirst : Room arena (bodyBudget row) := hr.mono (by rw [hbudget]; omega)
        step with matches_body_at_spec arena body transform transform row config.symbols _ hi hs hrepr hroomFirst
          as ⟨recognizes, a1, h1, hbody'⟩
        split
        · rename_i hgood
          have hcanonical := hbody' hgood
          step with Usize.sub_spec (x := config.row_limit) (y := 1#usize) (by scalar_tac)
            as ⟨outputLimit, _⟩
          have hroomNext : Room a1 (13 * config.output_states.val.length) := h1.room (hbudget ▸ hr)
          have hsource : SourceAt P (names transform.val) config.transducer_rows 0#usize := by
            intro output hv
            exact canonical_binding _ hv P (names transform.val) row hlen hrow' hcanonical
          refine WP.spec_mono (finish_preimage_spec a1 definitions P transform filter 0#usize config
            outputLimit h1.inv (hp.extends h1.extends) hnames hs hroomNext hsource) ?_
          rintro ⟨result, next⟩ ⟨h2, hdecision⟩
          exact ⟨by rw [hbudget]; exact h1.trans h2, hdecision⟩
        · exact (WP.spec_ok _).mpr ⟨h1.mono (by rw [hbudget]; omega), trivial⟩

/-- Every completed native emptiness result is exact for the original
source query at its declared sort interpretation. Refusals preserve the
snapshot and make no emptiness claim. -/
theorem try_empty_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (expr : eval.Expr) (q : Rel) (config : word_preimage_plan.Config)
    (hi : Inv arena) (hp : ProgramAt nm names arena definitions P) (hnames : Function.Injective names)
    (hq : ExprAt nm names arena expr q) (hs : SymbolsAt nm config.symbols)
    (hr : Room arena (planBudget config)) :
    word_preimage_plan.try_empty arena definitions expr config ⦃ result next =>
      Reads arena next (planBudget config) ∧ Decides P q result ⦄ := by
  unfold word_preimage_plan.try_empty
  cases hq <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
  case seq htransform hinverse =>
    cases htransform <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
    case call transform =>
      cases hinverse <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
      case conv hfilter =>
        cases hfilter <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
        case call filter =>
          exact run_spec arena definitions P transform filter config hi hp hnames hs hr

def rowsBudget (rows : List word_transducer.Row) : Nat :=
  (rows.map bodyBudget).sum

private theorem rowsBudget_take_le (rows : List word_transducer.Row) (count : Nat) :
    rowsBudget (rows.take count) ≤ rowsBudget rows := by
  calc
    _ ≤ rowsBudget (rows.take count ++ rows.drop count) := by
      simp only [rowsBudget, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _
    _ = _ := by rw [List.take_append_drop]

private theorem rowsBudget_take_succ {rows : List word_transducer.Row} {i : Nat}
    (hi : i < rows.length) :
    rowsBudget (rows.take (i + 1)) = rowsBudget (rows.take i) + bodyBudget rows[i] := by
  rw [List.take_succ_eq_append_getElem hi]
  simp only [rowsBudget, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

structure RowAt (names : Nat → Name) (states : List Usize)
    (body : Rel) (row : word_transducer.Row) : Prop where
  zero : row.zero.next.val < states.length
  one : row.one.next.val < states.length
  source : body = canonicalBodyAt
    (names (states[row.zero.next.val]'zero).val) (names (states[row.one.next.val]'one).val) row

/-- The checked native rows describe an exact prefix of the selected
definitions. Every edge names the definition at its hinted dense index. -/
def RowsAt (names : Nat → Name) (P : Program) (states : List Usize)
    (rows : List word_transducer.Row) (count : Nat) : Prop :=
  ∀ i (hr : i < rows.length) (hs : i < states.length), i < count →
    RowAt names states (P.body (names states[i].val)) rows[i]

private theorem matches_rows_loop_spec (arena current : store.Store) (definitions : Slice eval.Expr)
    (P : Program) (states : Slice Usize) (rows : Slice word_transducer.Row)
    (symbols : word_plan.WordSymbols) (index : Usize)
    (hP : ProgramAt nm names arena definitions P) (hs : SymbolsAt nm symbols)
    (hc : WordGrammarNative.Candidates states.val definitions.val.length)
    (hlen : rows.val.length = states.val.length)
    (hr : Room arena (rowsBudget rows.val)) (hindex : index.val ≤ rows.val.length)
    (hread : Reads arena current (rowsBudget (rows.val.take index.val)))
    (hrows : RowsAt names P states.val rows.val index.val) :
    word_preimage_plan.matches_rows_loop current definitions states rows symbols index ⦃ result next =>
      Reads arena next (rowsBudget rows.val) ∧
        (result = true → RowsAt names P states.val rows.val rows.val.length) ⦄ := by
  unfold word_preimage_plan.matches_rows_loop
  apply loop.spec_decr_nat (fun state : store.Store × Usize => rows.val.length - state.2.val)
    (fun state => state.2.val ≤ rows.val.length ∧
      Reads arena state.1 (rowsBudget (rows.val.take state.2.val)) ∧
      RowsAt names P states.val rows.val state.2.val)
  · rintro ⟨current, index⟩ ⟨hindex, hread, hrows⟩
    unfold word_preimage_plan.matches_rows_loop.body
    dsimp only at hindex hread hrows ⊢
    have failed : Reads arena current (rowsBudget rows.val) ∧
        ((false : Bool) = true → RowsAt names P states.val rows.val rows.val.length) :=
      ⟨hread.mono (rowsBudget_take_le _ _), by simp⟩
    split
    · have hrowIndex : index.val < rows.val.length := by scalar_tac
      have hstateIndex : index.val < states.val.length := hlen ▸ hrowIndex
      step with Slice.index_usize_spec states index hstateIndex as ⟨id, hid⟩
      step with Slice.index_usize_spec rows index hrowIndex as ⟨row, hrow⟩
      split
      · exact (WP.spec_ok _).mpr failed
      · have hz : row.zero.next.val < states.val.length := by scalar_tac
        split
        · exact (WP.spec_ok _).mpr failed
        · have ho : row.one.next.val < states.val.length := by scalar_tac
          have hidBound : id.val < definitions.val.length := by
            apply hc.bounds id
            rw [hid]
            exact List.getElem_mem _
          step with Slice.index_usize_spec definitions id hidBound as ⟨expr, he⟩
          step with Slice.index_usize_spec states row.zero.next hz as ⟨zeroTarget, hzero⟩
          step with Slice.index_usize_spec states row.one.next ho as ⟨oneTarget, hone⟩
          have hrepr := hP.extends hread.extends id.val
          rw [List.getElem?_eq_getElem hidBound, ← he] at hrepr
          have hbudget : rowsBudget (rows.val.take index.val) + bodyBudget row =
              rowsBudget (rows.val.take (index.val + 1)) := by
            rw [rowsBudget_take_succ hrowIndex, hrow]
          have hbudgetLe : rowsBudget (rows.val.take index.val) + bodyBudget row ≤ rowsBudget rows.val := by
            rw [hbudget]
            exact rowsBudget_take_le _ _
          have hroom : Room current (bodyBudget row) := hread.room (hr.mono hbudgetLe)
          step with matches_body_at_spec current expr zeroTarget oneTarget row symbols _ hread.inv hs
            hrepr hroom as ⟨recognized, next, hscan, hbody⟩
          have hreadNext := hread.trans hscan
          split
          · rename_i hmatched
            have hrowAt : RowAt names states.val (P.body (names id.val)) row := by
              exact ⟨hz, ho, by simpa only [hzero, hone] using hbody hmatched⟩
            step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
            have hn : after.val = index.val + 1 := by scalar_tac
            refine ⟨by omega, ?_, ?_, by omega⟩
            · rwa [hn, ← hbudget]
            · intro i hir his hi
              by_cases heq : i = index.val
              · subst i
                simpa only [hid, hrow] using hrowAt
              · exact hrows i hir his (by omega)
          · exact (WP.spec_ok _).mpr ⟨hreadNext.mono hbudgetLe, by simp⟩
    · rw [WP.spec_ok]
      have he : index.val = rows.val.length := by scalar_tac
      exact ⟨hread.mono (rowsBudget_take_le _ _), fun _ => he ▸ hrows⟩
  · exact ⟨hindex, hread, hrows⟩

/-- The extracted scan checks every supplied transition and final suffix
while reading only the selected source definitions. -/
theorem matches_rows_spec (arena : store.Store) (definitions : Slice eval.Expr)
    (P : Program) (states : Slice Usize) (rows : Slice word_transducer.Row)
    (symbols : word_plan.WordSymbols) (hi : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (hs : SymbolsAt nm symbols)
    (hc : WordGrammarNative.Candidates states.val definitions.val.length)
    (hlen : rows.val.length = states.val.length)
    (hr : Room arena (rowsBudget rows.val)) :
    word_preimage_plan.matches_rows arena definitions states rows symbols ⦃ result next =>
      Reads arena next (rowsBudget rows.val) ∧
        (result = true → RowsAt names P states.val rows.val rows.val.length) ⦄ := by
  unfold word_preimage_plan.matches_rows
  apply matches_rows_loop_spec arena arena definitions P states rows symbols 0#usize hP hs hc hlen hr
    (by simp) (Reads.refl _ hi _)
  intro i _ _ h
  simp at h

theorem rows_sourceAt (P : Program) (states : List Usize) (rows : Slice word_transducer.Row)
    (raw start : Usize) (hlen : rows.val.length = states.length)
    (hrows : RowsAt names P states rows.val rows.val.length)
    (hunique : states.Nodup) (hnames : Function.Injective names)
    (hpos : WordGrammarNative.PositionAt states raw start) :
    SourceAt P (names raw.val) rows start := by
  intro output hv
  let labels : WordTransducerNative.SourceState ⟨rows, start, output⟩ ↪ Name :=
    ⟨fun state => names (states[state.val]'(hlen ▸ state.isLt)).val, by
      intro a b hab
      apply Fin.ext
      have he := hnames hab
      have he' : states[a.val]'(hlen ▸ a.isLt) = states[b.val]'(hlen ▸ b.isLt) :=
        UScalar.eq_of_val_eq he
      exact hunique.eq_of_getElem_eq _ _ he'⟩
  refine ⟨labels, ?_, WordTransducer.check_correct.mpr ?_⟩
  · change names (states[start.val]'(hlen ▸ hv.1.1)).val = names raw.val
    rw [hpos.found (hlen ▸ hv.1.1)]
  · intro state
    have hrow := hrows state.val state.isLt (hlen ▸ state.isLt) state.isLt
    change P.body (names (states[state.val]'(hlen ▸ state.isLt)).val) =
      (WordTransducerNative.sourceModel ⟨rows, start, output⟩ hv).body labels state
    rw [hrow.source]
    rfl

def multiPlanBudget (multi : word_preimage_plan.MultiConfig) : Nat :=
  rowsBudget multi.config.transducer_rows.val + 13 * multi.config.output_states.val.length

private theorem run_multi_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (transform filter : Usize) (multi : word_preimage_plan.MultiConfig)
    (hi : Inv arena) (hp : ProgramAt nm names arena definitions P) (hnames : Function.Injective names)
    (hs : SymbolsAt nm multi.config.symbols) (hr : Room arena (multiPlanBudget multi)) :
    word_preimage_plan.run_multi arena definitions transform filter multi ⦃ result next =>
      Reads arena next (multiPlanBudget multi) ∧
        Decides P (queryShape (names transform.val) (names filter.val)) result ⦄ := by
  have refused (decision : word_preimage_plan.Decision)
      (h : Decides P (queryShape (names transform.val) (names filter.val)) decision) :
      Reads arena arena (multiPlanBudget multi) ∧
        Decides P (queryShape (names transform.val) (names filter.val)) decision :=
    ⟨Reads.refl _ hi _, h⟩
  unfold word_preimage_plan.run_multi
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (refused _ trivial)
  · rename_i hlimit
    split
    · exact (WP.spec_ok _).mpr (refused _ trivial)
    · have hlen : multi.config.transducer_rows.val.length = multi.transform_states.val.length := by scalar_tac
      step with WordGrammarNative.valid_states_spec multi.transform_states definitions.len as ⟨valid, hc⟩
      split
      · rename_i hvalid
        have hstates := hc hvalid
        step with WordGrammarNative.position_spec multi.transform_states transform as ⟨start, hpos⟩
        split
        · exact (WP.spec_ok _).mpr (refused _ trivial)
        · have hrRows : Room arena (rowsBudget multi.config.transducer_rows.val) :=
            hr.mono (Nat.le_add_right _ _)
          step with matches_rows_spec arena definitions P multi.transform_states multi.config.transducer_rows
            multi.config.symbols hi hp hs hstates hlen hrRows as ⟨matched, scanned, hscan, hrows⟩
          split
          · rename_i hmatched
            step with Usize.sub_spec (x := multi.config.row_limit) (y := multi.transform_states.len)
              (by scalar_tac) as ⟨outputLimit, _⟩
            have hroomNext : Room scanned (13 * multi.config.output_states.val.length) := hscan.room hr
            have hsource := rows_sourceAt P multi.transform_states.val multi.config.transducer_rows
              transform start hlen (hrows hmatched) hstates.unique hnames hpos
            refine WP.spec_mono (finish_preimage_spec scanned definitions P transform filter start multi.config
              outputLimit hscan.inv (hp.extends hscan.extends) hnames hs hroomNext hsource) ?_
            rintro ⟨decision, next⟩ ⟨hread, hdecision⟩
            exact ⟨hscan.trans hread, hdecision⟩
          · exact (WP.spec_ok _).mpr ⟨hscan.mono (Nat.le_add_right _ _), trivial⟩
      · exact (WP.spec_ok _).mpr (refused _ trivial)

/-- Every decided result refers to the actual program query. The supplied
rows and state IDs are accepted only after their source bodies are checked. -/
theorem try_empty_multi_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (expr : eval.Expr) (q : Rel) (multi : word_preimage_plan.MultiConfig)
    (hi : Inv arena) (hp : ProgramAt nm names arena definitions P) (hnames : Function.Injective names)
    (hq : ExprAt nm names arena expr q) (hs : SymbolsAt nm multi.config.symbols)
    (hr : Room arena (multiPlanBudget multi)) :
    word_preimage_plan.try_empty_multi arena definitions expr multi ⦃ result next =>
      Reads arena next (multiPlanBudget multi) ∧ Decides P q result ⦄ := by
  unfold word_preimage_plan.try_empty_multi
  cases hq <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
  case seq htransform hinverse =>
    cases htransform <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
    case call transform =>
      cases hinverse <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
      case conv hfilter =>
        cases hfilter <;> try exact (WP.spec_ok _).mpr ⟨Reads.refl _ hi _, trivial⟩
        case call filter =>
          exact run_multi_spec arena definitions P transform filter multi hi hp hnames hs hr

end RwLogVerified.WordPreimagePlan
