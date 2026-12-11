import RwLogVerified.CanonicalMap.Entry

/-! # Checked decoding of canonical source sets -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.CanonicalMaps (Codec binary)
open RwLog.Optimized.GroundCanonicalMaps (KeySet setCodec compareGround Map)

namespace RwLogVerified.CanonicalSet

open CanonicalMap

structure SymbolsAt (nm : Option Nat → Sym) (symbols : canonical_set.Symbols) : Prop where
  nil : nm (some symbols.nil.val) = "nil"
  cons : nm (some symbols.cons.val) = "cons"

structure TagRanks (ranks : Slice U32) (symbols : canonical_set.Symbols) : Prop where
  nil : symbols.nil.val < ranks.val.length
  cons : symbols.cons.val < ranks.val.length

def CheckedResult {α : Type} (expected : α → Prop) : core.result.Result α canonical_map.Error → Prop
  | .Ok value => expected value
  | .Err error => error = .CapacityLimit

theorem check_spec (nm : Option Nat → Sym) (arena : store.Store) (ranks : Slice U32)
    (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (hsy : SymbolsAt nm symbols) (ht : TagRanks ranks symbols) :
    canonical_set.check arena ranks symbols limits ⦃ CheckedResult (fun _ => LimitsAt arena limits) ⦄ := by
  unfold canonical_set.check
  step with CanonicalMap.check_limits_spec arena limits as ⟨checked, hchecked⟩
  cases checked with
  | Err error =>
    cases error with
    | Malformed | UnmappedSymbol => exact False.elim hchecked
    | CapacityLimit => simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, CheckedResult]
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have htags : symbols.nil ≠ symbols.cons := by
      intro he
      have hn := hsy.nil
      rw [he, hsy.cons] at hn
      contradiction
    rw [ite_eq_right htags]
    have hn := List.getElem?_eq_getElem ht.nil
    step with rank_known_spec ranks symbols.nil hn as ⟨out, hout⟩
    subst out
    simp only [bind_ok]
    have hc := List.getElem?_eq_getElem ht.cons
    step with rank_known_spec ranks symbols.cons hc as ⟨out, hout⟩
    subst out
    simp only [bind_ok, WP.spec_ok]
    exact hchecked

theorem known_ground_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (term : store.TermId) (depth fuel : Usize) (value : GTerm) (hi : Inv arena)
    (hroom : Room arena fuel.val) (hvalue : RankedAt nm ranks arena.nodes.val term.val value) :
    canonical_map.ground arena term ranks depth fuel ⦃ out s remaining =>
      Budget arena s fuel remaining ∧ CheckedResult (fun _ => True) out ⦄ := by
  refine WP.spec_mono (ground_spec nm ranks arena term depth fuel hi hroom) ?_
  rintro ⟨out, s, remaining⟩ ⟨hbudget, hground⟩
  refine ⟨hbudget, ?_⟩
  cases out with
  | Ok _ => trivial
  | Err error =>
    cases error with
    | Malformed | UnmappedSymbol => exact False.elim (hground ⟨value, hvalue⟩)
    | CapacityLimit => rfl

def keys (set : KeySet) : List GTerm := set.rows.map Prod.fst

theorem sorted_keys (set : KeySet) : (keys set).Pairwise (fun a b => compareGround a b = .lt) :=
  set.sorted.map _ fun _ _ h => h

def mirroredRows (members : List GTerm) : List Pair := members.map fun key => (key, key)

/-- Mirroring the keys lets set operations reuse the sorted map row routines. -/
def lookupModel (set : KeySet) : Map GTerm GTerm :=
  ⟨mirroredRows (keys set), (sorted_keys set).map _ fun _ _ h => h⟩

def sourceMembers : List GTerm → GTerm
  | [] => .sym "nil"
  | key :: tail => binary "cons" key (sourceMembers tail)

theorem sourceMembers_codec (set : KeySet) : sourceMembers (keys set) = setCodec.encode set := by
  change sourceMembers (set.rows.map Prod.fst) = Codec.ground.member.list.encode set.rows
  induction set.rows with
  | nil => rfl
  | cons row rest ih =>
    change binary "cons" row.1 (sourceMembers (rest.map Prod.fst)) =
      binary "cons" row.1 (Codec.ground.member.list.encode rest)
    rw [ih]

private structure DecodeState (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (limits : canonical_map.Limits) (fuel : Usize) (members : List GTerm)
    (state : store.Store × store.TermId × Usize × Vec canonical_map.Entry × Option store.TermId) : Prop where
  budget : Budget arena state.1 fuel state.2.2.1
  bounded : state.2.2.2.1.val.length ≤ limits.rows.val
  decoded : ∃ prior rest, prior ++ rest = members ∧
    RowsAt nm ranks arena.nodes.val state.2.2.2.1.val (mirroredRows prior) ∧
    RankedAt nm ranks arena.nodes.val state.2.1.val (sourceMembers rest) ∧
    FoundAt nm ranks arena.nodes.val state.2.2.2.2 prior.getLast?

private theorem decode_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits) (fuel : Usize)
    (members : List GTerm) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (hi : Inv arena) (hroom : Room arena fuel.val) (hcap : limits.rows.val < Usize.max)
    (hsorted : members.Pairwise (fun a b => compareGround a b = .lt))
    (hroot : RankedAt nm ranks arena.nodes.val root.val (sourceMembers members)) :
    canonical_set.decode_rows_loop arena root ranks symbols limits fuel (Vec.new canonical_map.Entry) none ⦃ out s f =>
      Budget arena s fuel f ∧ CheckedResult (fun rows =>
        RowsAt nm ranks arena.nodes.val rows.val (mirroredRows members) ∧ rows.val.length ≤ limits.rows.val) out ⦄ := by
  unfold canonical_set.decode_rows_loop
  apply loop.spec_decr_nat (fun state : store.Store × store.TermId × Usize × Vec canonical_map.Entry ×
      Option store.TermId => state.2.1.val) (DecodeState nm ranks arena limits fuel members)
  · rintro ⟨s, term, f, rows, previous⟩ ⟨hb, hbound, prior, rest, hsplit, hrows, hterm, hprev⟩
    unfold canonical_set.decode_rows_loop.body
    dsimp only at hb hbound hrows hterm hprev ⊢
    step with inspect_spec s term f hb.inv (hb.room hroom) as ⟨out, s₁, f₁, hb₁, he⟩
    have hbudget := hb.trans hb₁
    rw [he, hb.nodes]
    by_cases hz : f.val = 0
    · rw [ite_eq_left hz]
      simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, WP.spec_ok, hbudget, CheckedResult]
    · rw [ite_eq_right hz]
      cases rest with
      | nil =>
        have hn := sym_view hnames hterm symbols.nil (by rw [hsy.nil]; rfl)
        rw [hn]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, ↓reduceIte, WP.spec_ok]
        have hprior : prior = members := by simpa only [List.append_nil] using hsplit
        exact ⟨hbudget, hprior ▸ hrows, hbound⟩
      | cons head tail =>
        obtain ⟨applied, next, hn, hprefix, htail⟩ := app_view hterm
        obtain ⟨cons, key, hp, htag, hkey⟩ := app_view hprefix
        have htag' := sym_view hnames htag symbols.cons (by rw [hsy.cons])
        have hoperand : OperandAt arena.nodes.val applied symbols.cons key := ⟨cons, hp, htag'⟩
        have hlt : next.val < term.val := (hi.shape.fits term.val _ hn).2
        rw [hn]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        split
        · exact (WP.spec_ok _).mpr ⟨hbudget, rfl⟩
        · have hpush : rows.val.length < Usize.max := by scalar_tac
          have hsize : rows.val.length + 1 ≤ limits.rows.val := by scalar_tac
          step with operand_spec s₁ applied symbols.cons f₁ hbudget.inv (hbudget.room hroom)
            as ⟨operand, s₂, f₂, hb₂, hop⟩
          have hb₁₂ := hbudget.trans hb₂
          rw [hbudget.nodes] at hop
          cases operand with
          | Err error =>
            cases error with
            | Malformed | UnmappedSymbol => exact False.elim (hop key hoperand)
            | CapacityLimit =>
              simp only [residual_same, bind_ok, WP.spec_ok]
              exact ⟨hb₁₂, rfl⟩
          | Ok actual =>
            have hactual := hop.unique hoperand
            subst actual
            simp only [bind_ok]
            step with known_ground_spec nm ranks s₂ key limits.depth f₂ head hb₁₂.inv
              (hb₁₂.room hroom) (hkey.rebase hb₁₂) as ⟨checked, s₃, f₃, hb₃, hcheck⟩
            have hb₁₂₃ := hb₁₂.trans hb₃
            cases checked with
            | Err error =>
              have eq : error = .CapacityLimit := hcheck
              subst error
              simp only [residual_same, bind_ok, WP.spec_ok]
              exact ⟨hb₁₂₃, rfl⟩
            | Ok _ =>
              simp only [bind_ok]
              let row : canonical_map.Entry := ⟨key, key⟩
              have advance (t : store.Store) (remaining : Usize) (out : Vec canonical_map.Entry)
                  (hread : Budget arena t fuel remaining) (hout : out.val = rows.val ++ [row]) :
                  DecodeState nm ranks arena limits fuel members (t, next, remaining, out, some key) ∧
                    next.val < term.val := by
                refine ⟨⟨hread, ?_, prior ++ [head], tail, ?_, ?_, htail, ?_⟩, hlt⟩
                · simpa [hout] using hsize
                · rw [List.append_assoc]
                  exact hsplit
                · rw [hout]
                  simpa only [mirroredRows, List.map_append, List.map_cons, List.map_nil] using
                    List.rel_append hrows (.cons (show EntryAt nm ranks arena.nodes.val row (head, head) from ⟨hkey, hkey⟩) .nil)
                · simpa [FoundAt, List.getLast?_append] using hkey
              cases previous with
              | none =>
                step with Vec.push_spec rows row hpush as ⟨out, hout⟩
                exact advance s₃ f₃ out hb₁₂₃ hout
              | some last =>
                cases hl : prior.getLast? with
                | none => simp [FoundAt, hl] at hprev
                | some old =>
                  have hlast : RankedAt nm ranks arena.nodes.val last.val old := by
                    simpa only [FoundAt, hl] using hprev
                  have hordered : (prior ++ head :: tail).Pairwise (fun a b => compareGround a b = .lt) :=
                    hsplit ▸ hsorted
                  have hless := (List.pairwise_append.mp hordered).2.2 old (List.mem_of_getLast? hl)
                    head List.mem_cons_self
                  step with compare_spec ranks hnames s₃ last key limits.depth f₃ hb₁₂₃.inv
                    (hb₁₂₃.room hroom) (hlast.rebase hb₁₂₃) (hkey.rebase hb₁₂₃)
                    as ⟨compared, s₄, f₄, hb₄, hcomparison⟩
                  have hbfinal := hb₁₂₃.trans hb₄
                  cases compared with
                  | Err error =>
                    have eq : error = .CapacityLimit := hcomparison
                    subst error
                    simp only [residual_same, bind_ok, WP.spec_ok]
                    exact ⟨hbfinal, rfl⟩
                  | Ok order =>
                    have eq : CanonicalMap.order order = .lt := hcomparison.trans hless
                    cases order with
                    | Less =>
                      simp only [bind_ok, ↓reduceIte]
                      step with Vec.push_spec rows row hpush as ⟨out, hout⟩
                      exact advance s₄ f₄ out hbfinal hout
                    | Equal | Greater => cases eq
  · exact ⟨Budget.refl arena fuel hi, by simp, [], members, rfl, .nil, hroot, trivial⟩

/-- Checked decoding keeps the decoded rows within the codec's row limit. -/
theorem decode_rows_bounded_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits) (fuel : Usize)
    (set : KeySet) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (hi : Inv arena) (hroom : Room arena fuel.val) (hcap : limits.rows.val < Usize.max)
    (hroot : RankedAt nm ranks arena.nodes.val root.val (setCodec.encode set)) :
    canonical_set.decode_rows arena root ranks symbols limits fuel ⦃ out s f =>
      Budget arena s fuel f ∧
        CheckedResult (fun rows =>
          RowsAt nm ranks arena.nodes.val rows.val (lookupModel set).rows ∧ rows.val.length ≤ limits.rows.val) out ⦄ :=
  decode_loop_spec nm ranks arena root symbols limits fuel (keys set) hnames hsy hi hroom hcap (sorted_keys set)
    (by rwa [sourceMembers_codec])

/-- On the ground set codec's ordinary list encoding, checked decoding
supplies the sorted keys and can only refuse for capacity. -/
theorem decode_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits) (fuel : Usize)
    (set : KeySet) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (hi : Inv arena) (hroom : Room arena fuel.val) (hcap : limits.rows.val < Usize.max)
    (hroot : RankedAt nm ranks arena.nodes.val root.val (setCodec.encode set)) :
    canonical_set.decode_rows arena root ranks symbols limits fuel ⦃ out s f =>
      Budget arena s fuel f ∧
        CheckedResult (fun rows => RowsAt nm ranks arena.nodes.val rows.val (lookupModel set).rows) out ⦄ := by
  refine WP.spec_mono (decode_rows_bounded_spec nm ranks arena root symbols limits fuel set hnames hsy hi hroom hcap
    hroot) ?_
  rintro ⟨out, _, _⟩ ⟨hb, hd⟩
  cases out with
  | Ok _ => exact ⟨hb, hd.1⟩
  | Err _ => exact ⟨hb, hd⟩

end RwLogVerified.CanonicalSet
