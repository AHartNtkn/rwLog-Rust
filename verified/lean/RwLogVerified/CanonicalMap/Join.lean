import RwLogVerified.CanonicalMap.Union
import RwLogVerified.FinitePlanHelpers
import RwLog.Optimized.CanonicalMapJoin

/-! # Exact native joins on the shared keys of checked source maps -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog RwLog.Optimized alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (compareGround mapCodec)
open RwLog.Optimized.CanonicalMaps (binary)
open RwLog.Optimized.CanonicalMapJoin
  (JoinedRow GroundMap joinRows joinRows_cons joinRows_nil_left joinRows_nil_right renderedRows)

namespace RwLogVerified.CanonicalMap

def JoinedAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (row : canonical_map.JoinedEntry) (model : JoinedRow) : Prop :=
  RankedAt nm ranks nodes row.key.val model.1 ∧
    RankedAt nm ranks nodes row.left.val model.2.1 ∧ RankedAt nm ranks nodes row.right.val model.2.2

abbrev JoinedRowsAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (rows : List canonical_map.JoinedEntry) (model : List JoinedRow) : Prop :=
  List.Forall₂ (JoinedAt nm ranks nodes) rows model

private theorem row_at (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (rows : Slice canonical_map.Entry) (model : List Pair) (index : Usize)
    (hat : RowsAt nm ranks arena.nodes.val rows.val model) (hi : index.val < rows.val.length) :
    Slice.index_usize rows index ⦃ entry => ∃ row, EntryAt nm ranks arena.nodes.val entry row ∧
      model.drop index.val = row :: model.drop (index.val + 1) ⦄ := by
  have hmodel : index.val < model.length := hat.length_eq ▸ hi
  step with Slice.index_usize_spec rows index hi as ⟨out, hout⟩
  refine ⟨model[index.val], ?_, List.drop_eq_getElem_cons hmodel⟩
  simpa only [List.get_eq_getElem, ← hout] using hat.get hi hmodel

private abbrev Cursor := store.Store × Usize × Vec canonical_map.JoinedEntry × Usize × Usize

private def pending (left right : List Pair) (cursor : Cursor) : Nat :=
  (left.length - cursor.2.2.2.1.val) + (right.length - cursor.2.2.2.2.val)

private structure JoinState (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : List Pair) (capacity fuel : Usize) (cursor : Cursor) : Prop where
  reads : Budget arena cursor.1 fuel cursor.2.1
  matchBound : cursor.2.2.1.val.length ≤ capacity.val
  leftIndex : cursor.2.2.2.1.val ≤ left.length
  rightIndex : cursor.2.2.2.2.val ≤ right.length
  processed : ∃ doneRows, JoinedRowsAt nm ranks arena.nodes.val cursor.2.2.1.val doneRows ∧
    doneRows ++ joinRows (left.drop cursor.2.2.2.1.val) (right.drop cursor.2.2.2.2.val) = joinRows left right

def JoinedRowsCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (model : List JoinedRow) (capacity : Usize) :
    core.result.Result (Vec canonical_map.JoinedEntry) canonical_map.Error → Prop
  | .Ok rows => JoinedRowsAt nm ranks arena.nodes.val rows.val model ∧ rows.val.length ≤ capacity.val
  | .Err error => error = .CapacityLimit

/-- The two-pointer scan advances after every comparison and publishes one
metadata row for each shared key. Comparisons spend the caller's read fuel. -/
theorem join_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry) (lmodel rmodel : List Pair) (depth capacity fuel : Usize)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val)
    (hlrows : RowsAt nm ranks arena.nodes.val left.val lmodel)
    (hrrows : RowsAt nm ranks arena.nodes.val right.val rmodel) :
    canonical_map.join_rows arena left right ranks depth capacity fuel ⦃ out s remaining =>
      Budget arena s fuel remaining ∧ JoinedRowsCheck nm ranks arena (joinRows lmodel rmodel) capacity out ⦄ := by
  have hllen := hlrows.length_eq
  have hrlen := hrrows.length_eq
  unfold canonical_map.join_rows canonical_map.join_rows_loop
  apply loop.spec_decr_nat (pending lmodel rmodel) (JoinState nm ranks arena lmodel rmodel capacity fuel)
  · rintro ⟨s, f, done, l, r⟩ ⟨hread, hcap, hl, hr, completed, hat, hcontinuation⟩
    unfold canonical_map.join_rows_loop.body
    dsimp only at hread hcap hl hr hat hcontinuation ⊢
    have finish (empty : joinRows (lmodel.drop l.val) (rmodel.drop r.val) = []) :
        JoinedRowsCheck nm ranks arena (joinRows lmodel rmodel) capacity (.Ok done) := by
      rw [empty, List.append_nil] at hcontinuation
      exact ⟨hcontinuation ▸ hat, hcap⟩
    split
    · have hli : l.val < left.val.length := by scalar_tac
      split
      · have hri : r.val < right.val.length := by scalar_tac
        step with row_at nm ranks arena left lmodel l hlrows hli as ⟨a, la, hla, hls⟩
        step with row_at nm ranks arena right rmodel r hrrows hri as ⟨b, rb, hrb, hrs⟩
        step with compare_spec ranks hnames s a.key b.key depth f hread.inv (hread.room hroom)
          (hla.1.rebase hread) (hrb.1.rebase hread) as ⟨comparison, next, rest, hcmpRead, hcmp⟩
        have hb := hread.trans hcmpRead
        cases comparison with
        | Err error =>
          have he : error = .CapacityLimit := hcmp
          subst error
          simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
          exact ⟨hb, rfl⟩
        | Ok ord =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          change order ord = compareGround la.1 rb.1 at hcmp
          have hj := joinRows_cons la rb (lmodel.drop (l.val + 1)) (rmodel.drop (r.val + 1))
          cases ord with
          | Less =>
            step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hincr⟩
            refine ⟨⟨hb, hcap, by change l'.val ≤ lmodel.length; omega, hr, completed, hat, ?_⟩,
              by simp only [pending, hincr]; omega⟩
            rw [hls, hrs, hj, ← hcmp] at hcontinuation
            simpa only [order, hincr, hrs] using hcontinuation
          | Greater =>
            step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hincr⟩
            refine ⟨⟨hb, hcap, hl, by change r'.val ≤ rmodel.length; omega, completed, hat, ?_⟩,
              by simp only [pending, hincr]; omega⟩
            rw [hls, hrs, hj, ← hcmp] at hcontinuation
            simpa only [order, hincr, hls] using hcontinuation
          | Equal =>
            dsimp only
            split
            · exact (WP.spec_ok _).mpr ⟨hb, rfl⟩
            · have hroomRow : done.val.length < capacity.val := by scalar_tac
              have hpush : done.val.length < Usize.max := by scalar_tac
              let result : canonical_map.JoinedEntry := ⟨a.key, a.value, b.value⟩
              step with Vec.push_spec done result hpush as ⟨out, hout⟩
              step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨l', hincL⟩
              step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨r', hincR⟩
              refine ⟨⟨hb, ?_, by change l'.val ≤ lmodel.length; omega,
                by change r'.val ≤ rmodel.length; omega, completed ++ [(la.1, la.2, rb.2)], ?_, ?_⟩,
                by simp only [pending, hincL, hincR]; omega⟩
              · change out.val.length ≤ capacity.val
                simp only [hout, List.length_append, List.length_singleton]
                omega
              · rw [hout]
                exact List.rel_append hat (.cons ⟨hla.1, hla.2, hrb.2⟩ .nil)
              · simp only [hincL, hincR, List.append_assoc, List.singleton_append]
                rw [hls, hrs, hj, ← hcmp] at hcontinuation
                exact hcontinuation
      · have hre : r.val = rmodel.length := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨hread, finish (by rw [hre, List.drop_length, joinRows_nil_right])⟩
    · have hle : l.val = lmodel.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hread, finish (by rw [hle, List.drop_length, joinRows_nil_left])⟩
  · exact ⟨Budget.refl arena fuel hi, by simp, by simp, by simp, [], .nil, by simp⟩

private structure PairState (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (joined : Slice canonical_map.JoinedEntry) (model : List JoinedRow)
    (state : store.Store × Vec canonical_map.Entry) : Prop where
  size : state.2.val.length ≤ joined.val.length
  charge : Growth arena state.1 (2 * state.2.val.length)
  rows : RowsAt nm ranks state.1.nodes.val state.2.val (renderedRows (model.take state.2.val.length))

private theorem pair_values_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (joined : Slice canonical_map.JoinedEntry) (pair : store.TermId) (model : List JoinedRow)
    (hi : Inv arena) (hroom : Room arena (2 * joined.val.length))
    (hjoined : JoinedRowsAt nm ranks arena.nodes.val joined.val model)
    (hpair : RankedAt nm ranks arena.nodes.val pair.val (.sym "pair")) :
    canonical_map.pair_values arena joined pair ⦃ rows s =>
      Growth arena s (2 * model.length) ∧ RowsAt nm ranks s.nodes.val rows.val (renderedRows model) ⦄ := by
  have hlen := hjoined.length_eq
  unfold canonical_map.pair_values canonical_map.pair_values_loop
  apply loop.spec_decr_nat (fun state : store.Store × Vec canonical_map.Entry =>
    joined.val.length - state.2.val.length) (PairState nm ranks arena joined model)
  · rintro ⟨s, rows⟩ ⟨hsize, hgrow, hrows⟩
    unfold canonical_map.pair_values_loop.body
    dsimp only at hsize hgrow hrows ⊢
    split
    · have hi' : rows.val.length < joined.val.length := by scalar_tac
      have hmodel : rows.val.length < model.length := hlen ▸ hi'
      step with Slice.index_usize_spec joined rows.len hi' as ⟨row, hrow⟩
      have hrow' : row = joined.val[rows.val.length] := by simpa only [Vec.len_val] using hrow
      have he : JoinedAt nm ranks arena.nodes.val row model[rows.val.length] := by
        simpa only [List.get_eq_getElem, ← hrow'] using hjoined.get hi' hmodel
      have htwo : Room s 2 := hgrow.room (hroom.mono (by omega))
      step with allocate_application nm ranks s pair row.left (.sym "pair") model[rows.val.length].2.1
        hgrow.inv (htwo.mono (by decide)) (hpair.extend hgrow) (he.2.1.extend hgrow)
        as ⟨first, s₁, h₁, hfirst⟩
      have hr₁ : Room s₁ 1 := h₁.room htwo
      step with allocate_application nm ranks s₁ first row.right
        (.app (.sym "pair") model[rows.val.length].2.1) model[rows.val.length].2.2
        h₁.inv hr₁ hfirst ((he.2.2.extend hgrow).extend h₁) as ⟨value, s₂, h₂, hvalue⟩
      let added : canonical_map.Entry := ⟨row.key, value⟩
      step with Vec.push_spec rows added (by scalar_tac) as ⟨out, hout⟩
      have hnew : out.val.length = rows.val.length + 1 := by simp [hout]
      have hBoth := h₁.trans h₂
      have hCombined := hgrow.trans hBoth
      refine ⟨⟨by change out.val.length ≤ joined.val.length; omega, ?_, ?_⟩, by omega⟩
      · have heq : 2 * out.val.length = 2 * rows.val.length + (1 + 1) := by omega
        exact heq ▸ hCombined
      · dsimp only
        rw [hnew, List.take_succ_eq_append_getElem hmodel, renderedRows, List.map_append, hout]
        have hentry : EntryAt nm ranks s₂.nodes.val added
            (model[rows.val.length].1, binary "pair" model[rows.val.length].2.1 model[rows.val.length].2.2) :=
          ⟨he.1.extend hCombined, hvalue⟩
        exact List.rel_append (hrows.extend hBoth) (.cons hentry .nil)
    · have hdone : rows.val.length = joined.val.length := by scalar_tac
      rw [WP.spec_ok]
      have he : rows.val.length = model.length := hdone.trans hlen
      exact ⟨by simpa only [he] using hgrow, by simpa only [he, List.take_length] using hrows⟩
  · refine ⟨by simp, ?_, .nil⟩
    simpa using Growth.refl arena hi

def JoinEncodeCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena next : store.Store)
    (fuel : Usize) (joined : List JoinedRow) (out : core.result.Result store.TermId canonical_map.Error) : Prop :=
  match out with
  | .Ok id => 4 + 6 * joined.length ≤ fuel.val ∧ Growth arena next (4 + 6 * joined.length) ∧
      RankedAt nm ranks next.nodes.val id.val (sourceRows (renderedRows joined))
  | .Err .CapacityLimit => fuel.val < 4 + 6 * joined.length ∧ next = arena
  | .Err _ => False

private theorem encode_joined_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (joined : Slice canonical_map.JoinedEntry) (symbols : canonical_map.Symbols) (fuel : Usize)
    (model : List JoinedRow) (hsy : SymbolsAt nm symbols) (htags : TagRanks ranks symbols)
    (hi : Inv arena) (hr : Room arena fuel.val)
    (hjoined : JoinedRowsAt nm ranks arena.nodes.val joined.val model) :
    canonical_map.encode_joined_rows arena joined symbols fuel ⦃ out s =>
      JoinEncodeCheck nm ranks arena s fuel model out ⦄ := by
  have hlen := hjoined.length_eq
  unfold canonical_map.encode_joined_rows
  split
  · exact (WP.spec_ok _).mpr ⟨by scalar_tac, rfl⟩
  · step with Usize.sub_spec (x := fuel) (y := 4#usize) (by scalar_tac) as ⟨margin, hmargin⟩
    step with Usize.div_spec margin (y := 6#usize) (by decide) as ⟨slots, hslots⟩
    split
    · exact (WP.spec_ok _).mpr ⟨by scalar_tac, rfl⟩
    · have hpreflight : 4 + 6 * model.length ≤ fuel.val := by scalar_tac
      step with allocate_symbol nm ranks arena symbols.pair "pair" hi (hr.mono (by omega))
        hsy.pair htags.2.2 as ⟨pair, s₁, hg₁, hpair⟩
      have hpairRoom : Room s₁ (2 * joined.val.length) := hg₁.room (hr.mono (by omega))
      have hjoined' : JoinedRowsAt nm ranks s₁.nodes.val joined.val model :=
        hjoined.imp fun _ _ h => ⟨h.1.extend hg₁, h.2.1.extend hg₁, h.2.2.extend hg₁⟩
      step with pair_values_spec nm ranks s₁ joined pair model hg₁.inv hpairRoom hjoined' hpair
        as ⟨entries, s₂, hg₂, hentries⟩
      have hg := hg₁.trans hg₂
      step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨fuel₁, h₁⟩
      step with Usize.mul_spec (x := 2#usize) (y := joined.len) (by scalar_tac) as ⟨paid, hpaid⟩
      step with Usize.sub_spec (x := fuel₁) (y := paid) (by scalar_tac) as ⟨fuel₂, h₂⟩
      have hremaining : 1 + 2 * model.length + fuel₂.val = fuel.val := by scalar_tac
      have hroom₂ : Room s₂ fuel₂.val := hg.room (by rwa [hremaining])
      have hrender : 3 + 4 * (renderedRows model).length ≤ fuel₂.val := by
        simp only [renderedRows, List.length_map]
        omega
      have hentries' : RowsAt nm ranks s₂.nodes.val entries.deref.val (renderedRows model) := by
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hentries
      step with encode_rows_spec nm ranks s₂ entries.deref symbols fuel₂ (renderedRows model) hsy htags
        hg.inv hroom₂ hentries' as ⟨out, s₃, hencode⟩
      cases out with
      | Err error =>
        cases error with
        | CapacityLimit => exact False.elim (Nat.not_lt_of_ge hrender hencode.1)
        | Malformed | UnmappedSymbol => exact False.elim hencode
      | Ok id =>
        have htotal := hg.trans hencode.2.1
        have he : 1 + 2 * model.length + (3 + 4 * (renderedRows model).length) =
            4 + 6 * model.length := by simp only [renderedRows, List.length_map]; omega
        exact ⟨hpreflight, he ▸ htotal, hencode.2.2⟩

/-- The canonical codec result, bounded match count, and complete output charge.
A capacity refusal leaves the input term records intact. -/
def JoinCheck (nm : Option Nat → Sym) (ranks : Slice U32) (arena next : store.Store)
    (limits : canonical_map.Limits) (capacity : Usize) (expected : GroundMap)
    (out : core.result.Result store.TermId canonical_map.Error) : Prop :=
  UnionCheck nm ranks arena next limits.ticks (mapCodec.encode expected) out ∧
    match out with
    | .Ok _ => expected.rows.length ≤ capacity.val ∧
        ∃ phase fuel, Budget arena phase limits.ticks fuel ∧
          4 + 6 * expected.rows.length ≤ fuel.val ∧ Growth phase next (4 + 6 * expected.rows.length)
    | .Err _ => True

theorem JoinCheck.decoded {nm : Option Nat → Sym} {ranks : Slice U32} {arena next : store.Store}
    {limits : canonical_map.Limits} {capacity : Usize} {expected : GroundMap} {id : store.TermId} {term : GTerm}
    (h : JoinCheck nm ranks arena next limits capacity expected (.Ok id))
    (hat : RankedAt nm ranks next.nodes.val id.val term) :
    mapCodec.decode term = some expected := by
  have hencoded : RankedAt nm ranks next.nodes.val id.val (mapCodec.encode expected) := h.1.2.2.2
  have he := FinitePlan.groundPattern_injective (hencoded.repr.unique hat.repr)
  rw [← he]
  exact mapCodec.roundtrip expected

private theorem join_capacity (nm : Option Nat → Sym) (ranks : Slice U32) (arena next : store.Store)
    (limits : canonical_map.Limits) (capacity : Usize) (expected : GroundMap) (fuel : Usize)
    (h : Budget arena next limits.ticks fuel) :
    JoinCheck nm ranks arena next limits capacity expected (.Err .CapacityLimit) :=
  ⟨union_capacity nm ranks arena next limits.ticks fuel _ h, trivial⟩

/-- Join the two decoded canonical maps on exactly their shared keys. The
result pairs the left and right values in that order at each shared key. -/
theorem join_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (capacity : Usize) (lmodel rmodel : GroundMap) (hnames : RankedSymbols nm ranks)
    (hsy : SymbolsAt nm symbols) (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (mapCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (mapCodec.encode rmodel)) :
    canonical_map.join arena left right ranks symbols limits capacity ⦃ out s =>
      JoinCheck nm ranks arena s limits capacity (CanonicalMapJoin.join lmodel rmodel) out ⦄ := by
  let expected := CanonicalMapJoin.join lmodel rmodel
  let joined := joinRows lmodel.rows rmodel.rows
  have hleftRaw : RawRows nm ranks arena.nodes.val symbols left lmodel.rows :=
    RawRows.of_ranked hnames hsy (by rwa [sourceRows_codec])
  have hrightRaw : RawRows nm ranks arena.nodes.val symbols right rmodel.rows :=
    RawRows.of_ranked hnames hsy (by rwa [sourceRows_codec])
  unfold canonical_map.join
  step with check_spec arena ranks symbols limits as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    cases error
    · exact False.elim (hc.2 hsy.distinct)
    · exact False.elim (hc.2.2 htags)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact join_capacity nm ranks arena arena limits capacity expected limits.ticks (Budget.refl arena limits.ticks hi)
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.1.2.2
    have hcap := hc.1.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena left symbols limits limits.ticks hnames hi hroom hcap
      as ⟨decodedL, s₁, f₁, hread₁, hdecodedL⟩
    cases decodedL with
    | Err error =>
      cases error
      · exact False.elim (hdecodedL ⟨lmodel, hleftRaw⟩)
      · exact False.elim (hdecodedL ⟨lmodel, hleftRaw⟩)
      · simp only [residual_same, bind_ok, WP.spec_ok]
        exact join_capacity nm ranks arena s₁ limits capacity expected f₁ hread₁
    | Ok leftRows =>
      simp only [bind_ok]
      obtain ⟨leftFound, hfL, hentriesL⟩ := hdecodedL
      have hsameL := decoded_model_unique hsy htags hfL hleftRaw
      subst leftFound
      step with decode_rows_spec nm ranks s₁ right symbols limits f₁ hnames hread₁.inv (hread₁.room hroom) hcap
        as ⟨decodedR, s₂, f₂, hread₂, hdecodedR⟩
      have hread₁₂ := hread₁.trans hread₂
      rw [hread₁.nodes] at hdecodedR
      cases decodedR with
      | Err error =>
        cases error
        · exact False.elim (hdecodedR ⟨rmodel, hrightRaw⟩)
        · exact False.elim (hdecodedR ⟨rmodel, hrightRaw⟩)
        · simp only [residual_same, bind_ok, WP.spec_ok]
          exact join_capacity nm ranks arena s₂ limits capacity expected f₂ hread₁₂
      | Ok rightRows =>
        simp only [bind_ok]
        obtain ⟨rightFound, hfR, hentriesR⟩ := hdecodedR
        have hsameR := decoded_model_unique hsy htags hfR hrightRaw
        subst rightFound
        have hl : RowsAt nm ranks s₂.nodes.val leftRows.deref.val lmodel.rows := by
          rw [hread₁₂.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hentriesL
        have hr : RowsAt nm ranks s₂.nodes.val rightRows.deref.val rmodel.rows := by
          rw [hread₁₂.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hentriesR
        step with join_rows_spec nm ranks s₂ leftRows.deref rightRows.deref lmodel.rows rmodel.rows
          limits.depth capacity f₂ hnames hread₁₂.inv (hread₁₂.room hroom) hl hr
          as ⟨matched, s₃, f₃, hread₃, hmatched⟩
        have hreads := hread₁₂.trans hread₃
        cases matched with
        | Err error =>
          have he : error = .CapacityLimit := hmatched
          subst error
          simp only [residual_same, bind_ok, WP.spec_ok]
          exact join_capacity nm ranks arena s₃ limits capacity expected f₃ hreads
        | Ok entries =>
          simp only [bind_ok]
          have hjoined : JoinedRowsAt nm ranks s₃.nodes.val entries.deref.val joined := by
            rw [hread₃.nodes]
            simpa only [Vec.deref, Vec.val, Slice.from_val, joined] using hmatched.1
          have hlen : joined.length = expected.rows.length := by
            simp [expected, CanonicalMapJoin.join, renderedRows, joined]
          have hbound : expected.rows.length ≤ capacity.val := by
            have hrowsLen : entries.val.length = joined.length := by
              simpa only [Vec.deref, Vec.val, Slice.from_val] using hjoined.length_eq
            rw [← hlen, ← hrowsLen]
            exact hmatched.2
          step with encode_joined_rows_spec nm ranks s₃ entries.deref symbols f₃ joined hsy htags
            hreads.inv (hreads.room hroom) hjoined as ⟨out, s₄, hencoded⟩
          cases out with
          | Err error =>
            cases error with
            | Malformed | UnmappedSymbol => exact False.elim hencoded
            | CapacityLimit =>
              have he : s₄ = s₃ := hencoded.2
              subst s₄
              exact join_capacity nm ranks arena s₃ limits capacity expected f₃ hreads
          | Ok id =>
            obtain ⟨hcost, hgrowth, hat⟩ := hencoded
            refine ⟨⟨hgrowth.inv, ?_, ?_, ?_⟩, hbound, s₃, f₃, hreads, hlen ▸ hcost, hlen ▸ hgrowth⟩
            · rw [hgrowth.ticks_eq]
              have ht := hreads.ticks
              omega
            · rw [← hreads.nodes]
              exact hgrowth.nodes
            · rw [← sourceRows_codec expected]
              exact hat

end RwLogVerified.CanonicalMap
