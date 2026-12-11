import RwLog.Optimized.WordGrammar
import RwLogVerified.WordAutomataIntersection
import RwLogVerified.WordPlan

/-!
# Native compilation of ordered binary word grammars

The checked source rows and the native table have the same ordered states.
Resource errors remain separate from decisions about the source language.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog RwLog.Optimized

namespace RwLogVerified.WordGrammarNative

open RwLog.Optimized.WordAutomata (DFA bitSymbol seedClause prefixClause stateBody language)
open RwLogVerified.WordAutomata (RustDfa Valid States model rowAt)
open RwLogVerified.WordPlan (Reads SymbolsAt OnSuccess)
open RwLogVerified.WordAutomataIntersection (Checked)
open RwLogVerified.WordAutomataSource (AlphabetAt GroundAt spineReads Classification observed)
open RwLog.Optimized.WordAnswer (Family)


variable {names : Nat → Name} {nm : Option Nat → Sym} {P : Program} {query : Rel}

abbrev Row := word_automata.Row

/-- The selected raw definition indices retain their order in the dense rows. -/
def selectedNames (names : Nat → Name) (states : List Usize) : List Name :=
  states.map fun state => names state.val

@[simp] theorem selectedNames_length (names : Nat → Name) (states : List Usize) :
    (selectedNames names states).length = states.length := by simp [selectedNames]

/-- Candidate validation checks the indices in the immutable definitions. -/
structure Candidates (states : List Usize) (definitions : Nat) : Prop where
  unique : states.Nodup
  bounds : ∀ i ∈ states, i.val < definitions

private theorem selectedNames_nodup {states : List Usize} (hs : states.Nodup)
    (hnames : Function.Injective names) : (selectedNames names states).Nodup := by
  apply hs.map
  intro a b h
  have he := hnames h
  scalar_tac

private def denseName (names : Nat → Name) (states : List Usize) (state : Fin states.length) : Name :=
  names (states.get state).val

/-- A recognized row relates exactly the corresponding raw source body
and the two bounded target indices. -/
structure RowAt (names : Nat → Name) (states : List Usize) (body : Rel) (row : Row) : Prop where
  zero : row.zero.val < states.length
  one : row.one.val < states.length
  source : body = .or (seedClause row.accepting)
    (.or (prefixClause false (denseName names states ⟨row.zero.val, zero⟩))
      (prefixClause true (denseName names states ⟨row.one.val, one⟩)))

/-- Successful reads align the table with an exact prefix of the selected
source state list. -/
structure RowsAt (names : Nat → Name) (P : Program) (states : List Usize) (rows : List Row) : Prop where
  bound : rows.length ≤ states.length
  at_index : ∀ i (hr : i < rows.length) (hs : i < states.length),
    RowAt names states (P.body (names states[i].val)) rows[i]

private def toSourceRow {states : List Usize} {body : Rel} {row : Row}
    (h : RowAt names states body row) : RwLog.Optimized.WordGrammar.Row (selectedNames names states).length :=
  ⟨row.accepting, ⟨row.zero.val, by simpa using h.zero⟩, ⟨row.one.val, by simpa using h.one⟩⟩

private theorem render_toSourceRow {states : List Usize} {body : Rel} {row : Row}
    (h : RowAt names states body row) :
    body = RwLog.Optimized.WordGrammar.renderRow (selectedNames names states) (toSourceRow h) := by
  refine h.source.trans ?_
  simp [RwLog.Optimized.WordGrammar.renderRow, RwLog.Optimized.WordGrammar.label, selectedNames,
    denseName, toSourceRow]

/-- The dense lookup returns the first matching position or the length. -/
structure PositionAt (states : List Usize) (target result : Usize) : Prop where
  bound : result.val ≤ states.length
  earlier : target ∉ states.take result.val
  found : ∀ h : result.val < states.length, states[result.val]'h = target

private theorem position_loop_spec (states : Slice Usize) (target index : Usize)
    (hb : index.val ≤ states.val.length) (hno : target ∉ states.val.take index.val) :
    word_grammar.position_loop states target index ⦃ result => PositionAt states.val target result ⦄ := by
  unfold word_grammar.position_loop
  apply loop.spec_decr_nat (fun i : Usize => states.val.length - i.val)
    (fun i => i.val ≤ states.val.length ∧ target ∉ states.val.take i.val)
  · intro cursor ⟨hBound, hEarlier⟩
    unfold word_grammar.position_loop.body
    dsimp only
    split
    · rename_i hlt
      have hIndex : cursor.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states cursor hIndex as ⟨id, hid⟩
      split
      · rename_i he
        rw [WP.spec_ok]
        exact ⟨hBound, hEarlier, fun _ => hid.symm.trans he⟩
      · rename_i hne
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨after, hAfter⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hAfter, List.take_succ_eq_append_getElem hIndex, ← hid, List.mem_append,
          List.mem_singleton]
        exact fun h => h.elim hEarlier (fun he => hne he.symm)
    · rename_i hge
      rw [WP.spec_ok]
      exact ⟨hBound, hEarlier, fun h => by scalar_tac⟩
  · exact ⟨hb, hno⟩

theorem position_spec (states : Slice Usize) (target : Usize) :
    word_grammar.position states target ⦃ result => PositionAt states.val target result ⦄ :=
  position_loop_spec states target 0#usize (by simp) (by simp)

private theorem valid_states_loop_spec (states : Slice Usize) (definitions index : Usize)
    (hindex : index.val ≤ states.val.length) (hprefix : Candidates (states.val.take index.val) definitions.val) :
    word_grammar.valid_states_loop states definitions index ⦃ out =>
      out.val ≤ states.val.length ∧ Candidates (states.val.take out.val) definitions.val ⦄ := by
  unfold word_grammar.valid_states_loop
  apply loop.spec_decr_nat (fun i : Usize => states.val.length - i.val)
    (fun i => i.val ≤ states.val.length ∧ Candidates (states.val.take i.val) definitions.val)
  · intro cursor ⟨hBound, hPrefix⟩
    unfold word_grammar.valid_states_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : cursor.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states cursor hi as ⟨id, hid⟩
      split
      · exact (WP.spec_ok _).mpr ⟨hBound, hPrefix⟩
      · rename_i hId
        step with position_spec states id as ⟨atIndex, hpos⟩
        split
        · exact (WP.spec_ok _).mpr ⟨hBound, hPrefix⟩
        · rename_i hposEq
          have hval : atIndex.val = cursor.val := by simpa using hposEq
          have he : atIndex = cursor := by scalar_tac
          subst atIndex
          step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨after, hn⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hn, List.take_succ_eq_append_getElem hi, ← hid]
          refine ⟨?_, ?_⟩
          · rw [← List.concat_eq_append, List.nodup_concat]
            exact ⟨hpos.earlier, hPrefix.unique⟩
          · intro key hk
            rw [List.mem_append, List.mem_singleton] at hk
            rcases hk with hk | rfl
            · exact hPrefix.bounds key hk
            · scalar_tac
    · exact (WP.spec_ok _).mpr ⟨hBound, hPrefix⟩
  · exact ⟨hindex, hprefix⟩

theorem valid_states_spec (states : Slice Usize) (definitions : Usize) :
    word_grammar.valid_states states definitions ⦃ result =>
      result = true → Candidates states.val definitions.val ⦄ := by
  unfold word_grammar.valid_states
  step with valid_states_loop_spec states definitions 0#usize (by simp) ⟨by simp, by simp⟩
    as ⟨out, hb, hp⟩
  rw [decide_eq_true_eq]
  intro he
  have he' : out.val = states.val.length := by scalar_tac
  simpa only [he', List.take_length] using hp

private theorem read_prefix_spec (arena : store.Store) (states : Slice Usize) (symbol : U32)
    (expr : eval.Expr) (source : Rel) (bit : Bool) (hi : Inv arena)
    (he : ExprAt nm names arena expr source) (hsym : nm (some symbol.val) = bitSymbol bit)
    (hr : Room arena 5) : word_grammar.read_prefix arena states symbol expr ⦃ result next =>
      Reads arena next 5 ∧ OnSuccess (fun index => ∃ hd : index.val < states.val.length,
        source = prefixClause bit (denseName names states.val ⟨index.val, hd⟩)) result ⦄ := by
  cases he <;> unfold word_grammar.read_prefix
  all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 5, trivial⟩
  case seq hcall hspan =>
    cases hcall
    all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 5, trivial⟩
    case call target =>
      cases hspan
      all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 5, trivial⟩
      case span original decoded hsp =>
        step with WordPlan.reads_prefix_span_spec arena original decoded symbol hi hsp hr
          as ⟨valid, after, hread, hspan⟩
        split
        · rename_i hv
          have he := hspan hv
          rw [hsym] at he
          step with position_spec states target as ⟨index, hpos⟩
          split
          · rename_i hlt
            have hb : index.val < states.val.length := by scalar_tac
            rw [WP.spec_ok]
            refine ⟨hread, hb, ?_⟩
            rw [prefixClause, he, denseName, List.get_eq_getElem, hpos.found hb]
          · exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
        · exact (WP.spec_ok _).mpr ⟨hread, trivial⟩

private theorem read_row_spec (arena : store.Store) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (expr : eval.Expr) (body : Rel) (hi : Inv arena) (he : ExprAt nm names arena expr body)
    (hs : SymbolsAt nm symbols) (hr : Room arena 13) :
    word_grammar.read_row arena states symbols expr ⦃ result next =>
      Reads arena next 13 ∧ OnSuccess (RowAt names states.val body) result ⦄ := by
  cases he <;> unfold word_grammar.read_row
  all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 13, trivial⟩
  case or seedExpr casesExpr seedBody caseBody hseed hcases =>
    cases hcases
    all_goals try exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi 13, trivial⟩
    case or zeroExpr oneExpr zeroBody oneBody hzero hone =>
      step with WordPlan.read_seed_spec arena symbols.nil seedExpr seedBody hi hseed hs.nil (hr.mono (by decide))
        as ⟨maybeSeed, afterSeed, hreadSeed, hS⟩
      cases maybeSeed with
      | none => exact (WP.spec_ok _).mpr ⟨hreadSeed.mono (by decide), trivial⟩
      | some accepted =>
        have hrSeed : Room afterSeed 10 := hreadSeed.room hr
        step with read_prefix_spec afterSeed states symbols.zero zeroExpr zeroBody false hreadSeed.inv
          (hzero.extends hreadSeed.extends) hs.zero (hrSeed.mono (by decide))
          as ⟨maybeZero, afterZero, hreadZero, hZ⟩
        have hreadSZ := hreadSeed.trans hreadZero
        cases maybeZero with
        | none => exact (WP.spec_ok _).mpr ⟨hreadSZ.mono (by decide), trivial⟩
        | some zero =>
          have hrZero : Room afterZero 5 := hreadSZ.room hr
          step with read_prefix_spec afterZero states symbols.one oneExpr oneBody true hreadZero.inv
            (hone.extends hreadSZ.extends) hs.one hrZero as ⟨maybeOne, afterOne, hreadOne, hO⟩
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

private theorem RowsAt.append_one {P : Program} {states : List Usize} {rows : List Row} {row : Row}
    (h : RowsAt names P states rows) (hi : rows.length < states.length)
    (hrow : RowAt names states (P.body (names states[rows.length].val)) row) :
    RowsAt names P states (rows ++ [row]) := by
  refine ⟨by simp; omega, ?_⟩
  intro i hr hs
  by_cases hb : i < rows.length
  · rw [List.getElem_append_left hb]
    exact h.at_index i hb hs
  · have hh : i = rows.length := by simp at hr; omega
    subst i
    simpa [List.getElem_append_right] using hrow

private theorem read_rows_loop_spec (arena current : store.Store) (definitions : Slice eval.Expr)
    (states : Slice Usize) (symbols : word_plan.WordSymbols) (P : Program) (rows : Vec Row)
    (hP : ProgramAt nm names arena definitions P) (hs : SymbolsAt nm symbols)
    (hc : Candidates states.val definitions.val.length) (hbound : states.val.length ≤ Usize.max)
    (hr : Room arena (13 * states.val.length)) (hread : Reads arena current (13 * rows.val.length))
    (hrows : RowsAt names P states.val rows.val) :
    word_grammar.read_rows_loop current definitions states symbols rows ⦃ result next =>
      Reads arena next (13 * states.val.length) ∧ RowsAt names P states.val result.val ⦄ := by
  unfold word_grammar.read_rows_loop
  apply loop.spec_decr_nat (fun c : store.Store × Vec Row => states.val.length - c.2.val.length)
    (fun c => Reads arena c.1 (13 * c.2.val.length) ∧ RowsAt names P states.val c.2.val)
  · rintro ⟨current, rows⟩ ⟨hread, hrows⟩
    dsimp only at hread hrows
    unfold word_grammar.read_rows_loop.body
    dsimp only
    split
    · rename_i hlt
      have hIndex : rows.val.length < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states rows.len hIndex as ⟨id, hid⟩
      have hIndex' : id.val < definitions.val.length := by
        apply hc.bounds id
        rw [hid]
        exact List.getElem_mem _
      step with Slice.index_usize_spec definitions id hIndex' as ⟨body, hbody⟩
      have hrepr := hP.extends hread.extends id.val
      rw [List.getElem?_eq_getElem hIndex', ← hbody] at hrepr
      have hroom : Room current 13 := by
        have ht := hread.ticks
        unfold Room at hr ⊢
        omega
      step with read_row_spec current states symbols body (P.body (names id.val)) hread.inv hrepr hs hroom
        as ⟨candidate, after, hRead, hRow⟩
      have hread' := hread.trans hRead
      cases candidate with
      | none =>
        rw [WP.spec_ok]
        exact ⟨hread'.mono (by omega), hrows⟩
      | some row =>
        step with Vec.push_spec rows row (hIndex.trans_le hbound) as ⟨out, hout⟩
        have hAppend : RowsAt names P states.val (rows.val ++ [row]) := by
          apply hrows.append_one hIndex
          change RowAt names states.val (P.body (names id.val)) row at hRow
          simpa only [hid, Vec.len_val] using hRow
        have hLen : out.val.length = rows.val.length + 1 := by simp [hout]
        refine ⟨?_, ?_, by omega⟩
        · rw [hLen, Nat.mul_succ]
          exact hread'
        · rw [hout]
          exact hAppend
    · rw [WP.spec_ok]
      exact ⟨hread.mono (Nat.mul_le_mul_left _ hrows.bound), hrows⟩
  · exact ⟨hread, hrows⟩

theorem read_rows_spec (arena : store.Store) (definitions : Slice eval.Expr) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (P : Program) (hI : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (hs : SymbolsAt nm symbols)
    (hc : Candidates states.val definitions.val.length) (hbound : states.val.length ≤ Usize.max)
    (hr : Room arena (13 * states.val.length)) :
    word_grammar.read_rows arena definitions states symbols ⦃ result next =>
      Reads arena next (13 * states.val.length) ∧ RowsAt names P states.val result.val ⦄ :=
  read_rows_loop_spec arena arena definitions states symbols P (Vec.new Row) hP hs hc hbound hr
    (Reads.refl arena hI _) ⟨by simp, fun _ h _ => by simp at h⟩

private theorem denseName_injective {states : List Usize} (hc : states.Nodup)
    (hnames : Function.Injective names) : Function.Injective (denseName names states) := by
  intro a b he
  have hv := hnames he
  have hid : states.get a = states.get b := by scalar_tac
  exact hc.get_inj_iff.mp hid

private def modelName (names : Nat → Name) (states : List Usize) (dfa : RustDfa)
    (hlen : dfa.rows.val.length = states.length) (s : States dfa) : Name :=
  denseName names states ⟨s.val, hlen ▸ s.isLt⟩

private theorem modelName_injective {states : List Usize} (hc : states.Nodup)
    (hnames : Function.Injective names) (dfa : RustDfa) (hlen : dfa.rows.val.length = states.length) :
    Function.Injective (modelName names states dfa hlen) := by
  intro a b he
  apply Fin.ext
  exact congrArg (fun index : Fin states.length => index.val) (denseName_injective hc hnames he)

private theorem model_source_call (P : Program) (states : List Usize) (dfa : RustDfa) (hv : Valid dfa)
    (hrows : RowsAt names P states dfa.rows.val) (hlen : dfa.rows.val.length = states.length)
    (hnames : Function.Injective names) (hunique : states.Nodup) :
    P.pairs (.call (modelName names states dfa hlen (model dfa hv).start)) =
      language (model dfa hv) (model dfa hv).start := by
  apply RwLog.Optimized.WordAutomata.pairs_stateBody
  · exact modelName_injective hunique hnames dfa hlen
  · intro s
    have he := (hrows.at_index s.val s.isLt (hlen ▸ s.isLt)).source
    change P.body (names (states.get ⟨s.val, hlen ▸ s.isLt⟩).val) = _
    rw [List.get_eq_getElem, he]
    rfl

private theorem model_start_label {states : List Usize} {dfa : RustDfa} {hv : Valid dfa}
    {hlen : dfa.rows.val.length = states.length} {start raw : Usize}
    (hstart : dfa.start = start) (hpos : PositionAt states raw start) :
    modelName names states dfa hlen (model dfa hv).start = names raw.val := by
  unfold modelName denseName
  have hval : (model dfa hv).start.val = start.val := congrArg UScalar.val hstart
  rw [List.get_eq_getElem]
  have hb : (model dfa hv).start.val < states.length := hlen ▸ (model dfa hv).start.isLt
  have hb' : start.val < states.length := hval ▸ hb
  have he : states[(model dfa hv).start.val]'hb = states[start.val]'hb' := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hb, ← List.getElem?_eq_getElem hb', hval]
  rw [he, hpos.found hb']

/-- A report reuses its two starts and the same checked row vector. -/
def reportModel (report : word_grammar.Report) (h : Checked report.language) :
    WordAnswer.Report (WordAutomataIntersection.left report.language).rows.val.length :=
  .fromNil (WordAutomataIntersection.family report.language h)

structure ExactAt (nm : Option Nat → Sym) (P : Program) (query : Rel) (report : word_grammar.Report) : Prop where
  checked : Checked report.language
  alphabet : AlphabetAt nm report.alphabet
  exact : P.pairs query = (reportModel report checked).den

private theorem report_source (P : Program) (states : List Usize) (report : word_grammar.Report)
    (hc : Checked report.language) (hrows : RowsAt names P states report.language.rows.val)
    (hlen : report.language.rows.val.length = states.length) (hnames : Function.Injective names)
    (hunique : states.Nodup) (first second : Usize)
    (hposL : PositionAt states first report.language.first)
    (hposR : PositionAt states second report.language.second) :
    P.pairs (WordAnswer.generatorQuery (names first.val) (names second.val)) = (reportModel report hc).den := by
  let left := WordAutomataIntersection.left report.language
  let right := WordAutomataIntersection.right report.language
  have ht : left.rows.val = report.language.rows.val := by simp [left, Vec.deref]
  have hrows' : RowsAt names P states left.rows.val := ht ▸ hrows
  have hlen' : left.rows.val.length = states.length := (congrArg List.length ht).trans hlen
  have sourceL := model_source_call P states left hc.left_valid hrows' hlen' hnames hunique
  have sourceR := model_source_call P states right hc.right_valid hrows' hlen' hnames hunique
  rw [model_start_label (names := names) (hv := hc.left_valid) (hlen := hlen') rfl hposL] at sourceL
  rw [model_start_label (names := names) (hv := hc.right_valid) (hlen := hlen') rfl hposR] at sourceR
  change P.pairs (.call (names first.val)) ∩ P.pairs (.call (names second.val)) = _
  rw [sourceL, sourceR]
  ext pair
  rw [reportModel, WordAnswer.Report.mem_fromNil]
  constructor
  · rintro ⟨⟨a, hn, ha, hl⟩, ⟨b, _, hb, hr⟩⟩
    have he := RwLog.Optimized.WordAutomata.encode_injective (ha.symm.trans hb)
    subst b
    exact ⟨hn, a, ha.symm, hl, hr⟩
  · rintro ⟨hn, word, he, hl, hr⟩
    exact ⟨⟨word, hn, he.symm, hl⟩, ⟨word, hn, he.symm, hr⟩⟩

/-- Conservative native row bound, allowing room for geometric growth. -/
def maxRows : Nat := core.num.Isize.MAX.val.toNat / System.Platform.numBits

private theorem max_rows_spec : word_grammar.MAX_ROWS ⦃ limit => limit.val = maxRows ⦄ := by
  unfold word_grammar.MAX_ROWS
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hmax⟩
  have hbits : core.num.Usize.BITS.val = System.Platform.numBits := by simp [core.num.Usize.BITS]
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rw [hbits]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  have hv : bits.val = System.Platform.numBits := hcast.trans hbits
  have hnz : bits.val ≠ 0 := by rw [hv]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := bits) hnz as ⟨limit, hlimit⟩
  have hm : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hmax
  rw [hlimit, hm, hv, maxRows]

def Compiles (nm : Option Nat → Sym) (P : Program) (query : Rel) : word_grammar.Compilation → Prop
  | .Exact report => ExactAt nm P query report
  | .Unsupported | .StateLimit => True

def Decides (P : Program) (query : Rel) : word_grammar.Decision → Prop
  | .DecidedEmpty empty => empty = true ↔ P.pairs query = ∅
  | .Unsupported | .StateLimit | .ProductLimit => True

private theorem try_report_calls_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (first second : Usize) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (rowLimit : Usize) (hnames : Function.Injective names) (hI : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (hs : SymbolsAt nm symbols)
    (hr : Room arena (13 * states.val.length)) :
    word_grammar.try_report arena definitions (.And (.Call first) (.Call second)) states symbols rowLimit
      ⦃ result next => Reads arena next (13 * states.val.length) ∧
        Compiles nm P (.and (.call (names first.val)) (.call (names second.val))) result ⦄ := by
  unfold word_grammar.try_report
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩
  · step with max_rows_spec as ⟨limit, _⟩
    split
    · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩
    · apply WP.spec_bind (WordPlan.alphabet_spec symbols hs)
      intro alphabet halphabet
      subst alphabet
      change (Std.bind (word_grammar.valid_states states definitions.len) _) ⦃ result next =>
        Reads arena next (13 * states.val.length) ∧
          Compiles nm P (.and (.call (names first.val)) (.call (names second.val))) result ⦄
      step with valid_states_spec states definitions.len as ⟨good, hgood⟩
      split
      · rename_i hchecked
        have hc := hgood hchecked
        step with position_spec states first as ⟨startL, hposL⟩
        step with position_spec states second as ⟨startR, hposR⟩
        split
        · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩
        · split
          · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩
          · step with read_rows_spec arena definitions states symbols P hI hP hs hc (by scalar_tac) hr
              as ⟨rows, after, hread, hrows⟩
            split
            · exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
            · rename_i hfull
              have hlen : rows.val.length = states.val.length := by scalar_tac
              step with WordAutomataIntersection.validate_spec rows startL startR as ⟨checked, hchecked⟩
              cases checked with
              | none => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
              | some language =>
                obtain ⟨rfl, hv⟩ := hchecked language rfl
                rw [WP.spec_ok]
                refine ⟨hread, hv, ⟨hs.nil, hs.zero, hs.one⟩, ?_⟩
                exact report_source P states.val _ hv hrows hlen hnames hc.unique first second hposL hposR
      · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩

/-- The compiled report denotes the whole source relation, including
when the recognized intersection has infinitely many words. -/
theorem try_report_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (expr : eval.Expr) (query : Rel) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (rowLimit : Usize) (hnames : Function.Injective names) (hI : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (he : ExprAt nm names arena expr query)
    (hs : SymbolsAt nm symbols) (hr : Room arena (13 * states.val.length)) :
    word_grammar.try_report arena definitions expr states symbols rowLimit ⦃ result next =>
      Reads arena next (13 * states.val.length) ∧ Compiles nm P query result ⦄ := by
  cases he
  case' and hleft hright =>
    cases hleft
    case' call first =>
      cases hright
      case call second =>
        exact try_report_calls_spec arena definitions P first second states symbols rowLimit
          hnames hI hP hs hr
  all_goals
    unfold word_grammar.try_report
    dsimp only
    split
    · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩
    · step with max_rows_spec as ⟨limit, _⟩
      split
      · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩
      · step with WordPlan.alphabet_spec symbols hs as ⟨alphabet, halphabet⟩
        subst alphabet
        exact (WP.spec_ok _).mpr ⟨Reads.refl arena hI _, trivial⟩

/-- Ground membership in a compiled report tests an output at the nil
endpoint. A rejected word and a term outside the alphabet both lie outside
the source report, and the classifier distinguishes their status. -/
theorem classify_output_spec (report : word_grammar.Report) (hrp : ExactAt nm P query report)
    (arena : store.Store) (handle : store.TermId) (term : GTerm) (hinj : Function.Injective nm)
    (hi : Inv arena) (ht : GroundAt nm arena handle term) (hr : Room arena (2 * spineReads term)) :
    word_grammar.Report.classify_output report arena handle ⦃ result next =>
      (result = .Classified true ↔ (Term.sym "nil", term) ∈ P.pairs query) ∧
      ∃ cost ≤ 2 * spineReads term, Classification arena next cost
        (WordAutomata.classify
          ((WordAutomataIntersection.family report.language hrp.checked).left.intersection
            (WordAutomataIntersection.family report.language hrp.checked).right) term) result ⦄ := by
  unfold word_grammar.Report.classify_output
  refine WP.spec_mono (WordAutomataIntersection.classify_spec report.language hrp.checked report.alphabet
    arena handle term hinj hrp.alphabet hi ht hr) ?_
  rintro ⟨result, next⟩ ⟨cost, hcost, h⟩
  refine ⟨?_, cost, hcost, h⟩
  rw [hrp.exact, reportModel, WordAnswer.Report.mem_fromNil]
  simp only [true_and, ← Family.contains_exact, Family.contains, h.accepted]
  generalize WordAutomata.classify _ term = expected
  cases expected <;> simp [observed]

/-- A raw binary word obeys the same whole source report. -/
theorem accepts_word_spec (report : word_grammar.Report) (hrp : ExactAt nm P query report) (word : Slice Bool) :
    word_grammar.Report.accepts_word report word ⦃ accepted =>
      accepted = true ↔ (Term.sym "nil", RwLog.Optimized.WordAutomata.encode word.val) ∈ P.pairs query ⦄ := by
  unfold word_grammar.Report.accepts_word
  refine WP.spec_mono (WordAutomataIntersection.accepts_spec report.language hrp.checked word) ?_
  intro accepted he
  rw [hrp.exact, reportModel, WordAnswer.Report.mem_fromNil]
  simp [← Family.contains_exact, he]

/-- A Boolean emptiness observation is exact; insufficient space leaves the
same report available for other operations. -/
theorem report_is_empty_spec (report : word_grammar.Report) (hrp : ExactAt nm P query report) (capacity : Usize) :
    word_grammar.Report.is_empty report capacity ⦃ result =>
      match result with
      | .Ok empty => empty = true ↔ P.pairs query = ∅
      | .Err _ => True ⦄ := by
  unfold word_grammar.Report.is_empty
  refine WP.spec_mono (WordAutomataIntersection.is_empty_spec report.language hrp.checked capacity) ?_
  intro result he
  cases result with
  | Err _ => trivial
  | Ok empty =>
    change empty = (WordAutomataIntersection.family report.language hrp.checked).isEmpty at he
    change empty = true ↔ P.pairs query = ∅
    rw [he, hrp.exact, reportModel, WordAnswer.Report.den, Set.image_eq_empty]
    exact Family.isEmpty_exact _

/-- The original emptiness entry point is an observation of the same compiled report. -/
theorem try_empty_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (expr : eval.Expr) (query : Rel) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (rowLimit pairLimit : Usize) (hnames : Function.Injective names) (hI : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (he : ExprAt nm names arena expr query)
    (hs : SymbolsAt nm symbols) (hr : Room arena (13 * states.val.length)) :
    word_grammar.try_empty arena definitions expr states symbols rowLimit pairLimit ⦃ result next =>
      Reads arena next (13 * states.val.length) ∧ Decides P query result ⦄ := by
  unfold word_grammar.try_empty
  step with try_report_spec arena definitions P expr query states symbols rowLimit hnames hI hP he hs hr
    as ⟨result, next, hread, hresult⟩
  cases result with
  | StateLimit => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
  | Unsupported => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
  | Exact report =>
    step with report_is_empty_spec report hresult pairLimit as ⟨decision, hdecision⟩
    cases decision with
    | Err _ => exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
    | Ok _ => exact (WP.spec_ok _).mpr ⟨hread, hdecision⟩

/-- A complete native scan gives exactly the accepting bits and transition
indices of the ordered Lean grammar compiled from the same source rows. -/
theorem compile_refines_lean_rows {P : Program} {states : List Usize} {rows : List Row}
    (hnames : Function.Injective names) (hunique : states.Nodup)
    (hrows : RowsAt names P states rows) (hlen : rows.length = states.length) (capacity : Nat)
    (hcap : states.length ≤ capacity) :
    ∃ grammar : RwLog.Optimized.WordGrammar.Grammar (selectedNames names states),
      RwLog.Optimized.WordGrammar.compile P (selectedNames names states) capacity = .compiled grammar ∧
        ∀ i (hr : i < rows.length) (hs : i < (selectedNames names states).length),
          let native := rows[i]'hr
          let source := grammar.row ⟨i, hs⟩
          source.accepting = native.accepting ∧ source.zero.val = native.zero.val ∧ source.one.val = native.one.val := by
  have bounds (row : Row) (hr : row ∈ rows) : row.zero.val < states.length ∧ row.one.val < states.length := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hs : i < states.length := hlen ▸ hi
    exact ⟨(hrows.at_index i hi hs).zero, (hrows.at_index i hi hs).one⟩
  let fromRow (row : {r : Row // r ∈ rows}) :
      RwLog.Optimized.WordGrammar.Row (selectedNames names states).length :=
    ⟨row.val.accepting, ⟨row.val.zero.val, by simpa using (bounds row.val row.prop).1⟩,
      ⟨row.val.one.val, by simpa using (bounds row.val row.prop).2⟩⟩
  let sourceRows := rows.attach.map fromRow
  let grammar : RwLog.Optimized.WordGrammar.Grammar (selectedNames names states) :=
    ⟨sourceRows, by simp [sourceRows, hlen], selectedNames_nodup hunique hnames⟩
  have hDecode (i : Nat) (hi : i < rows.length) (hs : i < (selectedNames names states).length) :
      grammar.row ⟨i, hs⟩ = toSourceRow (hrows.at_index i hi (hlen ▸ hi)) := by
    simp [RwLog.Optimized.WordGrammar.Grammar.row, grammar, sourceRows, fromRow, toSourceRow]
  refine ⟨grammar, ?_, ?_⟩
  · apply RwLog.Optimized.WordGrammar.compile_of_valid grammar capacity (by simpa using hcap)
    intro state
    have hi : state.val < rows.length := by simpa [hlen] using state.isLt
    have hs : state.val < states.length := hlen ▸ hi
    rw [hDecode state.val hi state.isLt]
    have he := render_toSourceRow (hrows.at_index state.val hi hs)
    have hLabel : RwLog.Optimized.WordGrammar.label (selectedNames names states) state =
        names (states[state.val]'hs).val := by
      unfold RwLog.Optimized.WordGrammar.label
      rw [List.get_eq_getElem]
      simp only [selectedNames, List.getElem_map]
    rw [hLabel]
    exact he
  · intro i hi hs
    rw [hDecode i hi hs]
    exact ⟨rfl, rfl, rfl⟩

/-- An oversized selection reports a row limit before reading a term. -/
theorem try_report_state_limit_spec (arena : store.Store) (definitions : Slice eval.Expr)
    (expr : eval.Expr) (states : Slice Usize) (symbols : word_plan.WordSymbols) (rowLimit : Usize)
    (h : rowLimit.val < states.val.length ∨ maxRows < states.val.length) :
    word_grammar.try_report arena definitions expr states symbols rowLimit ⦃ result next =>
      result = .StateLimit ∧ next = arena ⦄ := by
  unfold word_grammar.try_report
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  · rename_i hlimit
    step with max_rows_spec as ⟨max, hmax⟩
    have hbad : states.len > max := by
      rcases h with h | h <;> scalar_tac
    rw [ite_eq_left hbad, WP.spec_ok]
    exact ⟨rfl, rfl⟩

theorem try_empty_state_limit_spec (arena : store.Store) (definitions : Slice eval.Expr)
    (expr : eval.Expr) (states : Slice Usize) (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize)
    (h : rowLimit.val < states.val.length ∨ maxRows < states.val.length) :
    word_grammar.try_empty arena definitions expr states symbols rowLimit pairLimit ⦃ result next =>
      result = .StateLimit ∧ next = arena ⦄ := by
  unfold word_grammar.try_empty
  step with try_report_state_limit_spec arena definitions expr states symbols rowLimit h
    as ⟨result, next, hresult, hnext⟩
  subst result next
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩


/-- A single checked word grammar starts at the requested source body and
denotes exactly that call's relation from nil to encoded words. -/
structure DfaAt (P : Program) (targetName : Name) (start : Usize) (rows : Vec Row) : Prop where
  valid : Valid ⟨rows.deref, start⟩
  exact : P.pairs (.call targetName) = language (model ⟨rows.deref, start⟩ valid)
    (model ⟨rows.deref, start⟩ valid).start

private theorem dfa_source (P : Program) (states : List Usize) (rows : Vec Row)
    (start raw : Usize) (hlen : rows.val.length = states.length)
    (hrows : RowsAt names P states rows.val) (hnames : Function.Injective names)
    (hunique : states.Nodup) (hstart : start.val < states.length)
    (hpos : PositionAt states raw start) :
    DfaAt P (names raw.val) start rows := by
  let dfa : RustDfa := ⟨rows.deref, start⟩
  have he : dfa.rows.val = rows.val := by simp [dfa, Vec.deref]
  have hlen' : dfa.rows.val.length = states.length := (congrArg List.length he).trans hlen
  have hrows' : RowsAt names P states dfa.rows.val := he ▸ hrows
  have hv : Valid dfa := by
    refine ⟨hlen' ▸ hstart, ?_⟩
    intro row hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have hr := hrows'.at_index i hi (hlen' ▸ hi)
    exact ⟨hlen' ▸ hr.zero, hlen' ▸ hr.one⟩
  refine ⟨hv, ?_⟩
  have h := model_source_call P states dfa hv hrows' hlen' hnames hunique
  rw [model_start_label (names := names) (hv := hv) (hlen := hlen') rfl hpos] at h
  exact h

def DfaCompilationAt (P : Program) (targetName : Name) : word_grammar.DfaCompilation → Prop
  | .Exact start rows => DfaAt P targetName start rows
  | .Unsupported | .StateLimit => True

/-- Read only the chosen word grammar and bind its checked native DFA
to the actual designated source call. -/
theorem try_dfa_spec (arena : store.Store) (definitions : Slice eval.Expr) (P : Program)
    (raw : Usize) (states : Slice Usize) (symbols : word_plan.WordSymbols) (rowLimit : Usize)
    (hnames : Function.Injective names) (hi : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (hs : SymbolsAt nm symbols)
    (hr : Room arena (13 * states.val.length)) :
    word_grammar.try_dfa arena definitions raw states symbols rowLimit ⦃ result next =>
      Reads arena next (13 * states.val.length) ∧ DfaCompilationAt P (names raw.val) result ⦄ := by
  unfold word_grammar.try_dfa
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩
  · step with max_rows_spec as ⟨limit, _⟩
    split
    · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩
    · apply WP.spec_bind (WordPlan.alphabet_spec symbols hs)
      intro alphabet halphabet
      subst alphabet
      change (Std.bind (word_grammar.valid_states states definitions.len) _) ⦃ result next =>
        Reads arena next (13 * states.val.length) ∧ DfaCompilationAt P (names raw.val) result ⦄
      step with valid_states_spec states definitions.len as ⟨good, hgood⟩
      split
      · rename_i hchecked
        have hc := hgood hchecked
        step with position_spec states raw as ⟨start, hpos⟩
        split
        · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩
        · rename_i hstart
          have hbound : start.val < states.val.length := by scalar_tac
          step with read_rows_spec arena definitions states symbols P hi hP hs hc (by scalar_tac) hr
            as ⟨rows, after, hread, hrows⟩
          split
          · rename_i hfull
            have hlen : rows.val.length = states.val.length := by scalar_tac
            exact (WP.spec_ok _).mpr ⟨hread, dfa_source P states.val rows start raw hlen hrows hnames
              hc.unique hbound hpos⟩
          · exact (WP.spec_ok _).mpr ⟨hread, trivial⟩
      · exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, trivial⟩

end RwLogVerified.WordGrammarNative
