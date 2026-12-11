import RwLogVerified.CanonicalMap.Decode
import RwLogVerified.CanonicalMap.Limits

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.CanonicalMap

open RwLog.Optimized.CanonicalMaps (binary)
open RwLog.Optimized.GroundCanonicalMaps (mapCodec)

def sourceRows : List Pair → GTerm
  | [] => .sym "nil"
  | (key, value) :: tail => binary "cons" (binary "pair" key value) (sourceRows tail)

theorem sourceRows_codec (map : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm) :
    sourceRows map.rows = mapCodec.encode map := by
  change sourceRows map.rows = (RwLog.Optimized.CanonicalMaps.Codec.ground.pair.list).encode map.rows
  induction map.rows with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    change binary "cons" (binary "pair" key value) (sourceRows rest) =
      binary "cons" (binary "pair" key value) (RwLog.Optimized.CanonicalMaps.Codec.ground.pair.list.encode rest)
    rw [ih]

theorem RawRows.ranked {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root : store.TermId} {values : List Pair}
    (hsy : SymbolsAt nm symbols) (hcovered : TagRanks ranks symbols)
    (h : RawRows nm ranks nodes symbols root values) :
    RankedAt nm ranks nodes root.val (sourceRows values) := by
  induction h with
  | nil hn =>
    rw [sourceRows, ← hsy.nil]
    exact .sym hn hcovered.1
  | @cons root applied tail row pair rest hn hs he _ ih =>
    obtain ⟨packed, keyPrefix, hcons, hpair, hkey⟩ := hs
    obtain ⟨consId, hc, hcSym⟩ := hcons
    obtain ⟨pairId, hp, hpSym⟩ := hkey
    have hconsRank : RankedAt nm ranks nodes consId.val (.sym "cons") := by
      rw [← hsy.cons]
      exact .sym hcSym hcovered.2.1
    have hpairRank : RankedAt nm ranks nodes pairId.val (.sym "pair") := by
      rw [← hsy.pair]
      exact .sym hpSym hcovered.2.2
    obtain ⟨key, value⟩ := pair
    exact .app hn (.app hc hconsRank (.app hpair (.app hp hpairRank he.1) he.2)) ih

private theorem app_view {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {id : Nat} {left right : GTerm} (h : RankedAt nm ranks nodes id (.app left right)) :
    ∃ a b : store.TermId, nodes[id]? = some (.App a b) ∧
      RankedAt nm ranks nodes a.val left ∧ RankedAt nm ranks nodes b.val right := by
  cases h with
  | app hn hl hr => exact ⟨_, _, hn, hl, hr⟩

private theorem sym_view {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {id : Nat} {g : GTerm} (hname : RankedSymbols nm ranks)
    (h : RankedAt nm ranks nodes id g) (code : U32) (hg : g = .sym (nm (some code.val))) :
    nodes[id]? = some (.Sym code) := by
  cases h with
  | @sym _ symbol hs _ =>
    have hNames := Term.sym.inj hg
    have hIndex := Option.some.inj (hname.injective hNames)
    have hId : symbol = code := UScalar.eq_of_val_eq hIndex
    subst symbol
    exact hs
  | app _ _ _ => contradiction

theorem RawRows.of_ranked {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root : store.TermId} {values : List Pair}
    (hname : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (h : RankedAt nm ranks nodes root.val (sourceRows values)) :
    RawRows nm ranks nodes symbols root values := by
  induction values generalizing root with
  | nil => exact .nil (sym_view hname h symbols.nil (by rw [hsy.nil]; rfl))
  | cons row rest ih =>
    obtain ⟨key, value⟩ := row
    change RankedAt nm ranks nodes root.val
      (.app (.app (.sym "cons") (binary "pair" key value)) (sourceRows rest)) at h
    obtain ⟨applied, tail, hn, hprefix, htail⟩ := app_view h
    obtain ⟨consId, pair, hc, hcons, hpair⟩ := app_view hprefix
    obtain ⟨keyPrefix, valueId, hp, hpref, hvalue⟩ := app_view hpair
    obtain ⟨pairId, keyId, hk, htag, hkey⟩ := app_view hpref
    have hconsS := sym_view hname hcons symbols.cons (by rw [hsy.cons])
    have hpairS := sym_view hname htag symbols.pair (by rw [hsy.pair])
    exact .cons (row := ⟨keyId, valueId⟩) hn ⟨pair, keyPrefix, ⟨consId, hc, hconsS⟩, hp, ⟨pairId, hk, hpairS⟩⟩
      ⟨hkey, hvalue⟩ (ih htail)

theorem decoded_model_unique {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root : store.TermId}
    {a b : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm}
    (hsy : SymbolsAt nm symbols) (hcovered : TagRanks ranks symbols)
    (ha : RawRows nm ranks nodes symbols root a.rows)
    (hb : RawRows nm ranks nodes symbols root b.rows) : a = b := by
  have he := (ha.ranked hsy hcovered).same (hb.ranked hsy hcovered)
  rw [sourceRows_codec, sourceRows_codec] at he
  apply Option.some.inj
  rw [← mapCodec.roundtrip a, ← mapCodec.roundtrip b, he]

/-- The public decoder checks bounds before reading the arena. Successful
rows describe the exact encoded canonical source map. -/
theorem decode_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (hnames : RankedSymbols nm ranks) (hsymbols : SymbolsAt nm symbols)
    (hcovered : TagRanks ranks symbols) (hinv : Inv arena) :
    canonical_map.decode arena root ranks symbols limits ⦃ out s =>
      (∃ f, Budget arena s limits.ticks f) ∧ DecodeCheck nm ranks arena.nodes.val symbols root out ⦄ := by
  unfold canonical_map.decode
  step with check_spec arena ranks symbols limits as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    cases error
    · exact False.elim (hc.2 hsymbols.distinct)
    · exact False.elim (hc.2.2 hcovered)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact ⟨⟨_, Budget.refl arena limits.ticks hinv⟩, trivial⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hr := hc.1.2.2
    have hcap := hc.1.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena root symbols limits limits.ticks hnames hinv hr hcap
      as ⟨out, s, f, hb, hd⟩
    exact ⟨⟨f, hb⟩, hd⟩

/-- Lookup on a supported canonical source term agrees with ground map lookup.
The result either preserves the exact original value handle or reports the
bounded operation could not finish. -/
theorem lookup_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root query : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (model : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hsymbols : SymbolsAt nm symbols)
    (hcovered : TagRanks ranks symbols) (hinv : Inv arena)
    (hmodel : RankedAt nm ranks arena.nodes.val root.val (mapCodec.encode model))
    (hquery : RankedAt nm ranks arena.nodes.val query.val wanted) :
    canonical_map.lookup arena root query ranks symbols limits ⦃ out s =>
      (∃ f, Budget arena s limits.ticks f) ∧ LookupCheck nm ranks s.nodes.val (model.lookup wanted) out ⦄ := by
  have hm : RawRows nm ranks arena.nodes.val symbols root model.rows :=
    RawRows.of_ranked hnames hsymbols (by rwa [sourceRows_codec])
  unfold canonical_map.lookup
  step with check_spec arena ranks symbols limits as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    cases error
    · exact False.elim (hc.2 hsymbols.distinct)
    · exact False.elim (hc.2.2 hcovered)
    · simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact ⟨⟨_, Budget.refl arena limits.ticks hinv⟩, rfl⟩
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hr := hc.1.2.2
    have hcap := hc.1.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena root symbols limits limits.ticks hnames hinv hr hcap
      as ⟨out, s, f, hb, hd⟩
    cases out with
    | Err error =>
      cases error
      · exact False.elim (hd ⟨model, hm⟩)
      · exact False.elim (hd ⟨model, hm⟩)
      · simp only [bind_ok, residual_same, WP.spec_ok]
        exact ⟨⟨_, hb⟩, rfl⟩
    | Ok entries =>
      simp only [bind_ok]
      obtain ⟨decoded, hdecoded, hrows⟩ := hd
      have heq := decoded_model_unique hsymbols hcovered hdecoded hm
      subst decoded
      step with ground_spec nm ranks s query limits.depth f hb.inv (hb.room hr)
        as ⟨verified, s₁, f₁, hb₁, hg⟩
      have hbudget := hb.trans hb₁
      rw [hb.nodes] at hg
      cases verified with
      | Err error =>
        cases error
        · exact False.elim (hg ⟨_, hquery⟩)
        · exact False.elim (hg ⟨_, hquery⟩)
        · simp only [bind_ok, residual_same, WP.spec_ok]
          exact ⟨⟨_, hbudget⟩, rfl⟩
      | Ok _ =>
        simp only [bind_ok]
        have hrows' : RowsAt nm ranks s₁.nodes.val entries.deref.val model.rows := by
          rw [hbudget.nodes]
          simpa only [Vec.deref, Vec.val, Slice.from_val] using hrows
        step with lookup_rows_spec nm ranks s₁ entries.deref query limits.depth f₁ model wanted
          hnames hbudget.inv (hbudget.room hr) hrows' (hquery.rebase hbudget)
          as ⟨ret, final, f', hbpost, hp⟩
        exact ⟨⟨_, hbudget.trans hbpost⟩, hp⟩

end RwLogVerified.CanonicalMap
