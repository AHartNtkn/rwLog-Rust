import RwLogVerified.TreeCardinalityNative
import RwLogVerified.TreeAutomataReach

/-!
# Constructing productive origins

The native search reconstructs a symbol or ordered application production for
one state in a discovery list. Application children have lower list indices.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_core alloc.vec

namespace RwLogVerified.ProductiveOrigins

open TreeAutomataNative (Machine SymbolRow Valid Known rawApplication applicationAt
  application_index_lt application_state_spec)
open TreeCardinalityNative (NativeProduction)

variable {nm : Option Nat → Sym}

def SymbolAt (symbols : List SymbolRow) (target : Usize) (index : Nat) : Prop :=
  (symbols[index]?).map tree_automata.SymbolRow.destination = some target

def SymbolResult (symbols : List SymbolRow) (target : Usize) : Option NativeProduction → Prop
  | some (.Tracked index) => SymbolAt symbols target index.val
  | some _ => False
  | none => ∀ index, ¬ SymbolAt symbols target index

private theorem symbol_origin_loop_spec (symbols : Slice SymbolRow) (target index : Usize)
    (hi : index.val ≤ symbols.val.length) (hprev : ∀ j < index.val, ¬ SymbolAt symbols.val target j) :
    tree_cardinality.symbol_origin_loop symbols target index ⦃ result => SymbolResult symbols.val target result ⦄ := by
  unfold tree_cardinality.symbol_origin_loop
  apply loop.spec_decr_nat (fun i : Usize => symbols.val.length - i.val)
    (fun i => i.val ≤ symbols.val.length ∧ ∀ j < i.val, ¬ SymbolAt symbols.val target j)
  · intro index ⟨hi, hprev⟩
    unfold tree_cardinality.symbol_origin_loop.body
    dsimp only
    split
    · have hidx : index.val < symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec symbols index hidx as ⟨row, hrow⟩
      have ha : SymbolAt symbols.val target index.val ↔ row.destination = target := by
        rw [SymbolAt, List.getElem?_eq_getElem hidx, ← hrow]
        simp
      split
      · rename_i hyes
        exact (WP.spec_ok _).mpr (ha.mpr hyes)
      · rename_i hno
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        by_cases he : j = index.val
        · exact he.symm ▸ (hno ∘ ha.mp)
        · exact hprev j (by omega)
    · have he : index.val = symbols.val.length := by scalar_tac
      apply (WP.spec_ok _).mpr
      intro j
      by_cases hj : j < symbols.val.length
      · exact hprev j (by omega)
      · simp [SymbolAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hj)]
  · exact ⟨hi, hprev⟩

private theorem symbol_origin_spec (symbols : Slice SymbolRow) (target : Usize) :
    tree_cardinality.symbol_origin symbols target ⦃ result => SymbolResult symbols.val target result ⦄ := by
  unfold tree_cardinality.symbol_origin
  exact symbol_origin_loop_spec symbols target 0#usize (by simp) (by simp)

def Earlier (states : List Usize) (rank : Nat) (state : Usize) : Prop :=
  ∃ i < rank, states[i]? = some state

def EarlierApp (machine : Machine) (states : List Usize) (rank : Nat) (target left right : Usize) : Prop :=
  Earlier states rank left ∧ Earlier states rank right ∧ rawApplication machine left right = some target

def RankedProducer (machine : Machine) (states : List Usize) (rank : Nat) (target : Usize) :
    NativeProduction → Prop
  | .Tracked index => SymbolAt machine.symbols.val target index.val
  | .Other => target = machine.default
  | .Application left right => EarlierApp machine states rank target left right

def PairHit (machine : Machine) (states : List Usize) (rank : Nat) (target : Usize) (i : Nat) : Prop :=
  ∃ l r, states[i / rank]? = some l ∧ states[i % rank]? = some r ∧ rawApplication machine l r = some target

def PairResult (machine : Machine) (states : List Usize) (rank : Nat) (target : Usize) :
    core.result.Result (Option NativeProduction) tree_cardinality.Failure → Prop
  | .Ok (some (.Application l r)) => EarlierApp machine states rank target l r
  | .Ok (some _) | .Err _ => False
  | .Ok none => ∀ left right, ¬ EarlierApp machine states rank target left right

private theorem all_pairs_of_prefix (machine : Machine) (states : List Usize) (rank : Nat) (target : Usize)
    (hn : ∀ i < rank * rank, ¬ PairHit machine states rank target i) :
    ∀ l r, ¬ EarlierApp machine states rank target l r := by
  rintro l r ⟨⟨il, hleft, hl⟩, ⟨ir, hright, hr⟩, happ⟩
  let i := il * rank + ir
  have hp := Nat.zero_lt_of_lt hright
  have hb : i < rank * rank := by
    calc
      i < il * rank + rank := Nat.add_lt_add_left hright _
      _ = (il + 1) * rank := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ rank * rank := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hleft)
  have hdiv : i / rank = il := by
    change (il * rank + ir) / rank = il
    rw [Nat.mul_comm il rank, Nat.mul_add_div hp, Nat.div_eq_of_lt hright, Nat.add_zero]
  have hmod : i % rank = ir := Nat.mul_add_mod_of_lt hright
  exact hn i hb ⟨l, r, hdiv.symm ▸ hl, hmod.symm ▸ hr, happ⟩

private theorem earlier_pair_loop_spec (machine : Machine) (hv : Valid machine) (states : Slice Usize)
    (target rank pairs index : Usize) (hrank : rank.val ≤ states.val.length)
    (hknown : Known (nm := nm) machine hv states.val) (hshape : pairs.val = rank.val * rank.val)
    (hi : index.val ≤ pairs.val) (hprev : ∀ j < index.val, ¬ PairHit machine states.val rank.val target j) :
    tree_cardinality.earlier_pair_loop machine.application machine.accepting.len states target rank pairs index
      ⦃ result => PairResult machine states.val rank.val target result ⦄ := by
  unfold tree_cardinality.earlier_pair_loop
  apply loop.spec_decr_nat (fun i : Usize => pairs.val - i.val)
    (fun i => i.val ≤ pairs.val ∧ ∀ j < i.val, ¬ PairHit machine states.val rank.val target j)
  · intro index ⟨hi, hprev⟩
    unfold tree_cardinality.earlier_pair_loop.body
    split
    · have hidx : index.val < pairs.val := by scalar_tac
      have hp : 0 < rank.val := by
        by_contra hn
        have hz : rank.val = 0 := by omega
        simp [hshape, hz] at hidx
      step with Usize.div_spec index (y := rank) (Nat.ne_of_gt hp) as ⟨iL, hiL⟩
      have hLowerL : iL.val < rank.val := by rw [hiL]; exact (Nat.div_lt_iff_lt_mul hp).mpr (hshape ▸ hidx)
      have hBoundL : iL.val < states.val.length := hLowerL.trans_le hrank
      step with Slice.index_usize_spec states iL hBoundL as ⟨left, heL⟩
      step with Usize.rem_spec index (y := rank) (Nat.ne_of_gt hp) as ⟨iR, hiR⟩
      have hLowerR : iR.val < rank.val := by rw [hiR]; exact Nat.mod_lt _ hp
      have hBoundR : iR.val < states.val.length := hLowerR.trans_le hrank
      step with Slice.index_usize_spec states iR hBoundR as ⟨right, heR⟩
      have hL : left.val < machine.accepting.val.length := hknown.bound (heL.symm ▸ List.getElem_mem hBoundL)
      have hR : right.val < machine.accepting.val.length := hknown.bound (heR.symm ▸ List.getElem_mem hBoundR)
      have haL : states.val[index.val / rank.val]? = some left := by
        rw [← hiL, List.getElem?_eq_getElem hBoundL, heL]
      have haR : states.val[index.val % rank.val]? = some right := by
        rw [← hiR, List.getElem?_eq_getElem hBoundR, heR]
      have hSmallL : ¬ left ≥ machine.accepting.len := by scalar_tac
      have hSmallR : ¬ right ≥ machine.accepting.len := by scalar_tac
      simp only [ite_eq_right hSmallL, ite_eq_right hSmallR]
      step with application_state_spec machine hv left right hL hR as ⟨result, hresult⟩
      have hd : rawApplication machine left right = some result := by
        unfold rawApplication
        rw [List.getElem?_eq_getElem (application_index_lt machine hv ⟨left.val, hL⟩ ⟨right.val, hR⟩)]
        apply congrArg some
        exact UScalar.eq_of_val_eq hresult.symm
      split
      · rename_i he
        have hA : EarlierApp machine states.val rank.val target left right :=
          ⟨⟨iL.val, hLowerL, hiL.symm ▸ haL⟩, ⟨iR.val, hLowerR, hiR.symm ▸ haR⟩, he ▸ hd⟩
        exact (WP.spec_ok _).mpr hA
      · rename_i hn
        have hn' : ¬ PairHit machine states.val rank.val target index.val := by
          rintro ⟨l, r, hl, hr, h⟩
          obtain rfl := Option.some.inj (hl.symm.trans haL)
          obtain rfl := Option.some.inj (hr.symm.trans haR)
          exact hn (Option.some.inj (hd.symm.trans h))
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        refine ⟨by omega, ?_, by omega⟩
        intro i he
        by_cases hEq : i = index.val
        · exact hEq.symm ▸ hn'
        · exact hprev i (by omega)
    · have he : index.val = pairs.val := by scalar_tac
      exact (WP.spec_ok _).mpr (all_pairs_of_prefix machine states.val rank.val target (fun i hi => hprev i (by omega)))
  · exact ⟨hi, hprev⟩

private theorem earlier_pair_spec (machine : Machine) (hv : Valid machine) (states : Slice Usize)
    (target rank pairs : Usize) (hrank : rank.val ≤ states.val.length)
    (hknown : Known (nm := nm) machine hv states.val) (hshape : pairs.val = rank.val * rank.val) :
    tree_cardinality.earlier_pair machine.application machine.accepting.len states target rank pairs
      ⦃ result => PairResult machine states.val rank.val target result ⦄ := by
  unfold tree_cardinality.earlier_pair
  exact earlier_pair_loop_spec machine hv states target rank pairs 0#usize hrank hknown hshape (by simp) (by simp)

def OriginResult (machine : Machine) (states : List Usize) (rank : Nat) (target : Usize) :
    core.result.Result (Option NativeProduction) tree_cardinality.Failure → Prop
  | .Ok (some production) => RankedProducer machine states rank target production
  | .Ok none => ∀ production, ¬ RankedProducer machine states rank target production
  | .Err _ => True

/-- A completed native origin lookup decides the existence of a production
whose children are strictly earlier than the requested state. -/
theorem productive_origin_spec (machine : Machine) (hv : Valid machine) (states : Slice Usize)
    (rank symbolLimit pairLimit : Usize) (hrank : rank.val < states.val.length)
    (hknown : Known (nm := nm) machine hv states.val) :
    tree_cardinality.productive_origin machine states rank symbolLimit pairLimit ⦃ result =>
      OriginResult machine states.val rank.val states.val[rank.val] result ⦄ := by
  unfold tree_cardinality.productive_origin
  simp only [tree_automata.parts, bind_ok]
  have hvalid : ¬ rank ≥ states.len := by scalar_tac
  change (if rank ≥ states.len then _ else _) ⦃ _ ⦄
  rw [ite_eq_right hvalid]
  step with Slice.index_usize_spec states rank hrank as ⟨target, htarget⟩
  rw [← htarget]
  have hb := hknown.bound (htarget.symm ▸ List.getElem_mem hrank)
  have hSmall : ¬ target ≥ machine.accepting.len := by scalar_tac
  rw [ite_eq_right hSmall]
  split
  · rename_i he
    exact (WP.spec_ok _).mpr he
  · rename_i hOther
    split
    · exact (WP.spec_ok _).mpr trivial
    · step with symbol_origin_spec machine.symbols target as ⟨sym, hsym⟩
      cases sym with
      | some production =>
        cases production with
        | Tracked index => exact (WP.spec_ok _).mpr hsym
        | Other => exact False.elim hsym
        | Application l r => exact False.elim hsym
      | none =>
        have missing (hn : ∀ l r, ¬ EarlierApp machine states.val rank.val target l r) :
            ∀ p, ¬ RankedProducer machine states.val rank.val target p := by
          intro p
          cases p with
          | Tracked index => exact hsym index.val
          | Other => exact hOther
          | Application l r => exact hn l r
        change (if rank = 0#usize then _ else _) ⦃ _ ⦄
        split
        · have hz : rank.val = 0 := by scalar_tac
          exact (WP.spec_ok _).mpr (missing (by simp [EarlierApp, Earlier, hz]))
        · have hp : 0 < rank.val := by scalar_tac
          step with Usize.div_spec pairLimit (y := rank) (Nat.ne_of_gt hp) as ⟨q, hq⟩
          split
          · exact (WP.spec_ok _).mpr trivial
          · rename_i hFits
            have hle : rank.val ≤ q.val := by scalar_tac
            rw [hq] at hle
            have hprod := (Nat.le_div_iff_mul_le hp).mp hle
            step with Usize.mul_spec (x := rank) (y := rank) (by scalar_tac) as ⟨pairs, hpairs⟩
            refine WP.spec_mono (earlier_pair_spec machine hv states target rank pairs hrank.le hknown hpairs) ?_
            intro result hresult
            cases result with
            | Err reason => exact False.elim hresult
            | Ok out =>
              cases out with
              | none => exact missing hresult
              | some production => cases production <;> first | exact hresult | exact False.elim hresult

open TreeCardinalityNative (Witness Produces OriginRank rankAt gradeAt)

/-- Copying discovery indices into a certificate's reach ranks makes each
reconstructed origin satisfy the existing native checker obligations. -/
theorem rankedProducer_checks (machine : Machine) (hv : Valid machine) (states : List Usize)
    (rows : List Witness) (width : rows.length = machine.accepting.val.length)
    (hknown : Known (nm := nm) machine hv states)
    (live : ∀ state ∈ states, gradeAt rows state.val ≠ .Empty)
    (ranks : ∀ i state, states[i]? = some state → rankAt rows state.val = i)
    (rank target : Usize) (production : NativeProduction)
    (hp : RankedProducer machine states rank.val target production) :
    Produces machine.symbols.val machine.default machine.application.val rows target.val production ∧
      OriginRank rows rank production := by
  cases production with
  | Other => exact ⟨congrArg UScalar.val hp, trivial⟩
  | Tracked index =>
    have he := congrArg (Option.map UScalar.val) hp
    exact ⟨by simpa [Produces, Option.map_map, Function.comp_def] using he, trivial⟩
  | Application left right =>
    obtain ⟨⟨i, hi, hl⟩, ⟨j, hj, hr⟩, happ⟩ := hp
    have hml := List.mem_of_getElem? hl
    have hmr := List.mem_of_getElem? hr
    refine ⟨⟨width.symm ▸ hknown.bound hml, width.symm ▸ hknown.bound hmr,
      live left hml, live right hmr, ?_⟩, ⟨ranks i left hl ▸ hi, ranks j right hr ▸ hj⟩⟩
    rw [width]
    exact congrArg (Option.map UScalar.val) happ


def OriginsAt (machine : Machine) (states : List Usize) (origins : List NativeProduction) : Prop :=
  ∀ i origin, origins[i]? = some origin →
    ∃ state, states[i]? = some state ∧ RankedProducer machine states i state origin

def BatchAt (machine : Machine) (states : List Usize) :
    core.result.Result (alloc.vec.Vec NativeProduction) tree_cardinality.OriginBatchFailure → Prop
  | .Ok origins => origins.val.length = states.length ∧ OriginsAt machine states origins.val
  | .Err (.Missing rank) => ∃ state, states[rank.val]? = some state ∧
      ∀ origin, ¬ RankedProducer machine states rank.val state origin
  | .Err (.Check _) => True

private theorem append_origin {machine : Machine} {states : List Usize} {origins : List NativeProduction}
    (h : OriginsAt machine states origins) {state : Usize} {origin : NativeProduction}
    (hstate : states[origins.length]? = some state)
    (hnew : RankedProducer machine states origins.length state origin) :
    OriginsAt machine states (origins ++ [origin]) := by
  intro i p hp
  by_cases hbefore : i < origins.length
  · rw [List.getElem?_append_left hbefore] at hp
    exact h i p hp
  · have hinside : i < (origins ++ [origin]).length := by
      by_contra hn
      simp [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hn)] at hp
    have he : i = origins.length := by simp only [List.length_append, List.length_singleton] at hinside; omega
    subst i
    rw [List.getElem?_append_right (by rfl), Nat.sub_self] at hp
    have hp' : origin = p := Option.some.inj hp
    exact ⟨state, hstate, hp' ▸ hnew⟩

private theorem productive_origins_loop_spec (machine : Machine) (hv : Valid machine)
    (states : Slice Usize) (symbolLimit pairLimit : Usize) (origins : alloc.vec.Vec NativeProduction)
    (rank : Usize) (hk : Known (nm := nm) machine hv states.val)
    (hlen : origins.val.length = rank.val) (hrank : rank.val ≤ states.val.length)
    (ho : OriginsAt machine states.val origins.val) :
    tree_cardinality.productive_origins_loop machine.symbols machine.default machine.application
      machine.accepting states symbolLimit origins pairLimit rank
      ⦃ result => BatchAt machine states.val result ⦄ := by
  unfold tree_cardinality.productive_origins_loop
  apply loop.spec_decr_nat
    (fun args : alloc.vec.Vec NativeProduction × Usize => states.val.length - args.2.val)
    (fun args => args.1.val.length = args.2.val ∧ args.2.val ≤ states.val.length ∧ OriginsAt machine states.val args.1.val)
  · rintro ⟨origins, rank⟩ ⟨hlen, hrank, ho⟩
    unfold tree_cardinality.productive_origins_loop.body
    dsimp only at hlen hrank ho ⊢
    split
    · have hidx : rank.val < states.val.length := by scalar_tac
      step with productive_origin_spec machine hv states rank symbolLimit pairLimit hidx hk as ⟨result, hresult⟩
      cases result with
      | Err failure => exact (WP.spec_ok _).mpr trivial
      | Ok op =>
        cases op with
        | none => exact (WP.spec_ok _).mpr ⟨_, List.getElem?_eq_getElem hidx, hresult⟩
        | some p =>
          have hspace : origins.val.length < Usize.max := by scalar_tac
          step with Vec.push_spec origins p hspace as ⟨out, hout⟩
          step with Usize.add_spec (x := rank) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have ha : OriginsAt machine states.val (origins.val ++ [p]) := by
            apply append_origin ho (state := states.val[rank.val])
            · rw [hlen, List.getElem?_eq_getElem hidx]
            · rw [hlen]
              exact hresult
          rw [hout, List.length_append, List.length_singleton]
          exact ⟨by omega, by omega, ha, by omega⟩
    · have he : rank.val = states.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hlen.trans he, ho⟩
  · exact ⟨hlen, hrank, ho⟩

/-- Batch production returns one checked ordered origin per state or a
specific missing prefix witness or capacity failure. -/
theorem productive_origins_spec (machine : Machine) (hv : Valid machine) (states : Slice Usize)
    (symbolLimit pairAllowance : Usize) (hk : Known (nm := nm) machine hv states.val) :
    tree_cardinality.productive_origins machine states symbolLimit pairAllowance ⦃ result =>
      BatchAt machine states.val result ⦄ := by
  unfold tree_cardinality.productive_origins
  step with core.slice.Slice.is_empty_spec states as ⟨empty, hempty⟩
  split
  · rename_i he
    have hz : states.val.length = 0 := by simpa [he, Slice.length] using hempty
    exact (WP.spec_ok _).mpr ⟨hz.symm, by simp [OriginsAt, Vec.new]⟩
  · rename_i he
    have hne : states.len.val ≠ 0 := by
      intro h
      exact he (hempty.mpr (show states.length = 0 from h))
    step with Usize.div_spec pairAllowance (y := states.len) hne as ⟨pairLimit, hPairLimit⟩
    exact productive_origins_loop_spec machine hv states symbolLimit pairLimit
      (Vec.new NativeProduction) 0#usize hk (by simp [Vec.new]) (by simp) (by simp [OriginsAt, Vec.new])

end RwLogVerified.ProductiveOrigins
