import RwLogVerified.CanonicalSet.Decode

/-! # Checked membership and disjointness of canonical source sets -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec
open RwLog.Optimized.GroundCanonicalMaps (KeySet setCodec compareGround Map)
open RwLog.Optimized.GroundCanonicalMaps.Map
  (intersectionRows intersectionRows_cons intersectionRows_nil_left intersectionRows_nil_right)

namespace RwLogVerified.CanonicalSet

open CanonicalMap

/-- A completed observation is exact. A capacity refusal publishes no
new arena nodes and stays within the input tick budget. -/
def AnswerAt (arena next : store.Store) (limits : canonical_map.Limits) (expected : Bool)
    (out : core.result.Result Bool canonical_map.Error) : Prop :=
  Inv next ∧ next.nodes.val = arena.nodes.val ∧ next.ticks.val ≤ arena.ticks.val + limits.ticks.val ∧
    CheckedResult (· = expected) out

private theorem budget_answer {arena next : store.Store} {limits : canonical_map.Limits} {remaining : Usize}
    {expected : Bool} {out : core.result.Result Bool canonical_map.Error}
    (hb : Budget arena next limits.ticks remaining) (he : CheckedResult (· = expected) out) :
    AnswerAt arena next limits expected out := by
  refine ⟨hb.inv, hb.nodes, ?_, he⟩
  have ht := hb.ticks
  omega

private theorem modeled_membership (set : KeySet) (wanted : GTerm) :
    ((lookupModel set).lookup wanted).isSome = set.contains wanted := by
  apply Bool.eq_iff_iff.mpr
  rw [KeySet.contains_exact]
  have he : wanted ∈ set.elements ↔ wanted ∈ keys set := by
    simp [Map.elements, keys]
  rw [he]
  constructor
  · intro hs
    cases h : (lookupModel set).lookup wanted with
    | none => simp [h] at hs
    | some value =>
      have hr := (Map.lookup_iff_mem (lookupModel set) wanted value).mp h
      change (wanted, value) ∈ mirroredRows (keys set) at hr
      obtain ⟨member, hm, hpair⟩ := List.mem_map.mp hr
      have hkey : member = wanted := congrArg Prod.fst hpair
      simpa only [hkey] using hm
  · intro h
    have pair : (wanted, wanted) ∈ (lookupModel set).rows :=
      List.mem_map.mpr ⟨wanted, h, rfl⟩
    rw [(Map.lookup_iff_mem (lookupModel set) wanted wanted).mpr pair]
    rfl

/-- Checked native membership agrees with the ground set codec. -/
theorem contains_spec (nm : Option Nat → Sym) (arena : store.Store) (term key : store.TermId)
    (ranks : Slice U32) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (set : KeySet) (wanted : GTerm) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hset : RankedAt nm ranks arena.nodes.val term.val (setCodec.encode set))
    (hkey : RankedAt nm ranks arena.nodes.val key.val wanted) :
    canonical_set.contains arena term key ranks symbols limits ⦃ out s =>
      AnswerAt arena s limits (set.contains wanted) out ⦄ := by
  unfold canonical_set.contains
  step with check_spec nm arena ranks symbols limits hsy htags as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    have he : error = .CapacityLimit := hc
    subst error
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    exact budget_answer (Budget.refl arena limits.ticks hi) rfl
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.2.2
    have hcap := hc.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena term symbols limits limits.ticks set hnames hsy hi hroom hcap hset
      as ⟨decoded, s₁, f₁, hb₁, hd⟩
    cases decoded with
    | Err error =>
      have he : error = .CapacityLimit := hd
      subst error
      simp only [residual_same, bind_ok, WP.spec_ok]
      exact budget_answer hb₁ rfl
    | Ok entries =>
      simp only [bind_ok]
      step with known_ground_spec nm ranks s₁ key limits.depth f₁ wanted hb₁.inv (hb₁.room hroom)
        (hkey.rebase hb₁) as ⟨ground, s₂, f₂, hb₂, hg⟩
      have hb₁₂ := hb₁.trans hb₂
      cases ground with
      | Err error =>
        have he : error = .CapacityLimit := hg
        subst error
        simp only [residual_same, bind_ok, WP.spec_ok]
        exact budget_answer hb₁₂ rfl
      | Ok _ =>
        simp only [bind_ok]
        have rows : RowsAt nm ranks s₂.nodes.val entries.deref.val (lookupModel set).rows := by
          rw [hb₁₂.nodes]
          simpa only [CheckedResult, Vec.deref, Vec.val, Slice.from_val] using hd
        step with lookup_rows_spec nm ranks s₂ entries.deref key limits.depth f₂ (lookupModel set) wanted
          hnames hb₁₂.inv (hb₁₂.room hroom) rows (hkey.rebase hb₁₂) as ⟨found, s₃, _, hb₃, hf⟩
        have hbfinal := hb₁₂.trans hb₃
        cases found with
        | Err error =>
          have he : error = .CapacityLimit := hf
          subst error
          simp only [residual_same, bind_ok, WP.spec_ok]
          exact budget_answer hbfinal rfl
        | Ok found =>
          have he : found.isSome = ((lookupModel set).lookup wanted).isSome := by
            cases found <;> cases h : (lookupModel set).lookup wanted <;> simp_all [LookupCheck, FoundAt]
          have hmem := he.trans (modeled_membership set wanted)
          cases found with
          | none =>
            simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
            exact budget_answer (out := .Ok false) hbfinal hmem
          | some _ =>
            simp only [bind_ok, WP.spec_ok, WP.uncurry'_pair]
            exact budget_answer (out := .Ok true) hbfinal hmem

private abbrev UnitRow := GTerm × Unit
private abbrev mapped (rows : List UnitRow) : List Pair := mirroredRows (rows.map Prod.fst)

private theorem cell_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (entries : Slice canonical_map.Entry) (model : List UnitRow) (index : Usize)
    (hrows : RowsAt nm ranks arena.nodes.val entries.val (mapped model)) (hi : index.val < entries.val.length) :
    Slice.index_usize entries index ⦃ entry =>
      ∃ pair, RankedAt nm ranks arena.nodes.val entry.key.val pair.1 ∧
        model.drop index.val = pair :: model.drop (index.val + 1) ⦄ := by
  have hm : index.val < (mapped model).length := hrows.length_eq ▸ hi
  have hm' : index.val < model.length := by simpa [mirroredRows] using hm
  step with Slice.index_usize_spec entries index hi as ⟨row, hrow⟩
  let pair := model[index.val]
  have hp : EntryAt nm ranks arena.nodes.val row (pair.1, pair.1) := by
    simpa [mirroredRows, ← hrow, pair] using hrows.get hi hm
  exact ⟨pair, hp.1, List.drop_eq_getElem_cons hm'⟩

private def emptyMeet (left right : List UnitRow) : Bool := (intersectionRows left right).isEmpty

private def pending (left right : KeySet) (state : store.Store × Usize × Usize × Usize) : Nat :=
  (left.rows.length - state.2.2.1.val) + (right.rows.length - state.2.2.2.val)

private theorem disjoint_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry) (lmodel rmodel : KeySet) (depth fuel : Usize)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val)
    (hleft : RowsAt nm ranks arena.nodes.val left.val (lookupModel lmodel).rows)
    (hright : RowsAt nm ranks arena.nodes.val right.val (lookupModel rmodel).rows) :
    canonical_set.disjoint_rows_loop arena left right ranks depth fuel 0#usize 0#usize ⦃ out s f =>
      Budget arena s fuel f ∧ CheckedResult (· = lmodel.disjoint rmodel) out ⦄ := by
  have hllen : left.val.length = lmodel.rows.length := by simpa [lookupModel, keys, mirroredRows] using hleft.length_eq
  have hrlen : right.val.length = rmodel.rows.length := by simpa [lookupModel, keys, mirroredRows] using hright.length_eq
  unfold canonical_set.disjoint_rows_loop
  apply loop.spec_decr_nat (pending lmodel rmodel) (fun state =>
    state.2.2.1.val ≤ lmodel.rows.length ∧ state.2.2.2.val ≤ rmodel.rows.length ∧
      Budget arena state.1 fuel state.2.1 ∧
      emptyMeet (lmodel.rows.drop state.2.2.1.val) (rmodel.rows.drop state.2.2.2.val) = lmodel.disjoint rmodel)
  · rintro ⟨s, f, l, r⟩ ⟨hl, hr, hb, hrest⟩
    unfold canonical_set.disjoint_rows_loop.body
    dsimp only at hl hr hb hrest ⊢
    have done (empty : emptyMeet (lmodel.rows.drop l.val) (rmodel.rows.drop r.val) = true) :
        true = lmodel.disjoint rmodel := empty.symm.trans hrest
    split
    · have hllt : l.val < left.val.length := by scalar_tac
      split
      · have hrlt : r.val < right.val.length := by scalar_tac
        step with cell_spec nm ranks arena left lmodel.rows l hleft hllt as ⟨lrow, a, ha, hls⟩
        step with cell_spec nm ranks arena right rmodel.rows r hright hrlt as ⟨rrow, b, hbRow, hrs⟩
        step with compare_spec ranks hnames s lrow.key rrow.key depth f hb.inv (hb.room hroom)
          (ha.rebase hb) (hbRow.rebase hb) as ⟨comp, next, remaining, hb₁, hcomp⟩
        have hbudget := hb.trans hb₁
        cases comp with
        | Err error =>
          have he : error = .CapacityLimit := hcomp
          subst error
          simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
          exact ⟨hbudget, rfl⟩
        | Ok order =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
          change CanonicalMap.order order = compareGround a.1 b.1 at hcomp
          have heq := intersectionRows_cons a b (lmodel.rows.drop (l.val + 1)) (rmodel.rows.drop (r.val + 1))
          change intersectionRows (a :: lmodel.rows.drop (l.val + 1)) (b :: rmodel.rows.drop (r.val + 1)) =
            (match compareGround a.1 b.1 with
            | .lt => intersectionRows (lmodel.rows.drop (l.val + 1)) (b :: rmodel.rows.drop (r.val + 1))
            | .eq => b :: intersectionRows (lmodel.rows.drop (l.val + 1)) (rmodel.rows.drop (r.val + 1))
            | .gt => intersectionRows (a :: lmodel.rows.drop (l.val + 1)) (rmodel.rows.drop (r.val + 1))) at heq
          cases order with
          | Less =>
            step with Usize.add_spec (x := l) (y := 1#usize) (by scalar_tac) as ⟨later, hinc⟩
            have hval : later.val = l.val + 1 := by scalar_tac
            refine ⟨by omega, hr, hbudget, ?_, by simp only [pending, hval]; omega⟩
            unfold emptyMeet at hrest ⊢
            rw [hval, hrs]
            rwa [hls, hrs, heq, ← hcomp] at hrest
          | Equal =>
            rw [WP.spec_ok]
            refine ⟨hbudget, ?_⟩
            unfold emptyMeet at hrest
            rwa [hls, hrs, heq, ← hcomp] at hrest
          | Greater =>
            step with Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac) as ⟨later, hinc⟩
            have hval : later.val = r.val + 1 := by scalar_tac
            refine ⟨hl, by omega, hbudget, ?_, by simp only [pending, hval]; omega⟩
            unfold emptyMeet at hrest ⊢
            rw [hval, hls]
            rwa [hls, hrs, heq, ← hcomp] at hrest
      · have hrend : r.val = rmodel.rows.length := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨hb, done (by simp [emptyMeet, hrend])⟩
    · have hlend : l.val = lmodel.rows.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hb, done (by simp [emptyMeet, hlend])⟩
  · exact ⟨by simp, by simp, Budget.refl arena fuel hi, by simp [emptyMeet, Map.disjoint, Map.rows_intersection]⟩

/-- A two-cursor query proves disjointness without building intersection rows. -/
theorem disjoint_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (left right : Slice canonical_map.Entry) (lmodel rmodel : KeySet) (depth fuel : Usize)
    (hnames : RankedSymbols nm ranks) (hi : Inv arena) (hroom : Room arena fuel.val)
    (hleft : RowsAt nm ranks arena.nodes.val left.val (lookupModel lmodel).rows)
    (hright : RowsAt nm ranks arena.nodes.val right.val (lookupModel rmodel).rows) :
    canonical_set.disjoint_rows arena left right ranks depth fuel ⦃ out s f =>
      Budget arena s fuel f ∧ CheckedResult (· = lmodel.disjoint rmodel) out ⦄ :=
  disjoint_loop_spec nm ranks arena left right lmodel rmodel depth fuel hnames hi hroom hleft hright

/-- A checked disjointness observation agrees with the source set codec. -/
theorem disjoint_spec (nm : Option Nat → Sym) (arena : store.Store) (left right : store.TermId)
    (ranks : Slice U32) (symbols : canonical_set.Symbols) (limits : canonical_map.Limits)
    (lmodel rmodel : KeySet) (hnames : RankedSymbols nm ranks) (hsy : SymbolsAt nm symbols)
    (htags : TagRanks ranks symbols) (hi : Inv arena)
    (hleft : RankedAt nm ranks arena.nodes.val left.val (setCodec.encode lmodel))
    (hright : RankedAt nm ranks arena.nodes.val right.val (setCodec.encode rmodel)) :
    canonical_set.disjoint arena left right ranks symbols limits ⦃ out s =>
      AnswerAt arena s limits (lmodel.disjoint rmodel) out ⦄ := by
  unfold canonical_set.disjoint
  step with check_spec nm arena ranks symbols limits hsy htags as ⟨checked, hc⟩
  cases checked with
  | Err error =>
    have he : error = .CapacityLimit := hc
    subst error
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    exact budget_answer (Budget.refl arena limits.ticks hi) rfl
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hroom := hc.2.2
    have hcap := hc.1.trans_lt max_rows_lt
    step with decode_rows_spec nm ranks arena left symbols limits limits.ticks lmodel hnames hsy hi hroom hcap hleft
      as ⟨decoded, s₁, f₁, hb₁, hd⟩
    cases decoded with
    | Err error =>
      have he : error = .CapacityLimit := hd
      subst error
      simp only [residual_same, bind_ok, WP.spec_ok]
      exact budget_answer hb₁ rfl
    | Ok leftRows =>
      simp only [bind_ok]
      step with decode_rows_spec nm ranks s₁ right symbols limits f₁ rmodel hnames hsy hb₁.inv (hb₁.room hroom)
        hcap (hright.rebase hb₁) as ⟨decodedRight, s₂, f₂, hb₂, hdr⟩
      have hb₁₂ := hb₁.trans hb₂
      cases decodedRight with
      | Err error =>
        have he : error = .CapacityLimit := hdr
        subst error
        simp only [residual_same, bind_ok, WP.spec_ok]
        exact budget_answer hb₁₂ rfl
      | Ok rightRows =>
        simp only [bind_ok]
        have leftAt : RowsAt nm ranks s₂.nodes.val leftRows.deref.val (lookupModel lmodel).rows := by
          rw [hb₁₂.nodes]
          simpa only [CheckedResult, Vec.deref, Vec.val, Slice.from_val] using hd
        have rightAt : RowsAt nm ranks s₂.nodes.val rightRows.deref.val (lookupModel rmodel).rows := by
          rw [hb₂.nodes]
          simpa only [CheckedResult, Vec.deref, Vec.val, Slice.from_val] using hdr
        step with disjoint_rows_spec nm ranks s₂ leftRows.deref rightRows.deref lmodel rmodel limits.depth f₂
          hnames hb₁₂.inv (hb₁₂.room hroom) leftAt rightAt as ⟨out, _, _, hb₃, ho⟩
        exact budget_answer (hb₁₂.trans hb₃) ho

end RwLogVerified.CanonicalSet
