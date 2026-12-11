import RwLogVerified.CanonicalMap.Core

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.CanonicalMap

open RwLog.Optimized.GroundCanonicalMaps (compareGround compareGround_lt compareGround_gt compareGround_eq
  structuralLT_trans)

abbrev Pair := GTerm × GTerm

def EntryAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (entry : canonical_map.Entry) (pair : Pair) : Prop :=
  RankedAt nm ranks nodes entry.key.val pair.1 ∧ RankedAt nm ranks nodes entry.value.val pair.2

abbrev RowsAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (entries : List canonical_map.Entry) (pairs : List Pair) : Prop :=
  List.Forall₂ (EntryAt nm ranks nodes) entries pairs

def FoundAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node) :
    Option store.TermId → Option GTerm → Prop
  | none, none => True
  | some id, some value => RankedAt nm ranks nodes id.val value
  | _, _ => False

def LookupCheck (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (expected : Option GTerm) : core.result.Result (Option store.TermId) canonical_map.Error → Prop
  | .Ok answer => FoundAt nm ranks nodes answer expected
  | .Err error => error = .CapacityLimit

private theorem lt_trans {x y z : GTerm} (h₁ : compareGround x y = .lt)
    (h₂ : compareGround y z = .lt) : compareGround x z = .lt :=
  (compareGround_lt _ _).2 (structuralLT_trans ((compareGround_lt _ _).1 h₁) ((compareGround_lt _ _).1 h₂))

private theorem lookup_none_below (rows : List Pair) (query : GTerm)
    (h : ∀ row ∈ rows, compareGround query row.1 = .lt) : rows.lookup query = none := by
  cases he : rows.lookup query with
  | none => rfl
  | some value =>
    have hm : (query, value) ∈ rows := by
      obtain ⟨earlier, suffix, hrows, _⟩ := List.lookup_eq_some_iff.1 he
      rw [hrows]
      exact List.mem_append_right _ List.mem_cons_self
    have hless := h (query, value) hm
    rw [(compareGround_eq query query).2 rfl] at hless
    contradiction

private theorem lookup_cons_eq (row : Pair) (rest : List Pair) (query : GTerm) :
    (row :: rest).lookup query = if query = row.1 then some row.2 else rest.lookup query := by
  obtain ⟨key, value⟩ := row
  by_cases he : query = key
  · subst key
    simp
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr he, he]

private theorem lookup_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena : store.Store) (rows : Slice canonical_map.Entry) (query : store.TermId)
    (depth fuel : Usize) (model : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val model.rows)
    (hquery : RankedAt nm ranks arena.nodes.val query.val wanted) :
    canonical_map.lookup_rows_loop arena rows query ranks depth fuel 0#usize ⦃ out s f =>
      Budget arena s fuel f ∧ LookupCheck nm ranks s.nodes.val (model.lookup wanted) out ⦄ := by
  unfold canonical_map.lookup_rows_loop
  let start := arena
  let credit := fuel
  apply loop.spec_decr_nat
    (fun state : store.Store × Usize × Usize => rows.val.length - state.2.2.val)
    (fun state => state.2.2.val ≤ rows.val.length ∧ Budget start state.1 credit state.2.1 ∧
      (model.rows.drop state.2.2.val).lookup wanted = model.lookup wanted)
  · rintro ⟨s, f, index⟩ ⟨hi, hb, hlook⟩
    unfold canonical_map.lookup_rows_loop.body
    dsimp only at hi hb hlook ⊢
    split
    · rename_i hlt
      have hr : index.val < rows.val.length := by scalar_tac
      have hm : index.val < model.rows.length := hrows.length_eq ▸ hr
      step with Slice.index_usize_spec rows index hr as ⟨row, hrow⟩
      let pair := model.rows[index.val]
      have hp : EntryAt nm ranks start.nodes.val row pair := by
        simpa only [List.get_eq_getElem, ← hrow] using hrows.get hr hm
      have href : model.rows.drop index.val = pair :: model.rows.drop (index.val + 1) :=
        List.drop_eq_getElem_cons hm
      step with compare_spec ranks hnames s query row.key depth f hb.inv (hb.room hroom)
        (hquery.rebase hb) (hp.1.rebase hb) as ⟨result, next, f', hc, hcompare⟩
      have hbudget := hb.trans hc
      cases result with
      | Err e =>
        have he : e = .CapacityLimit := hcompare
        subst e
        simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
        exact ⟨hbudget, rfl⟩
      | Ok found =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        change order found = compareGround wanted pair.1 at hcompare
        cases found with
        | Less =>
          rw [WP.spec_ok]
          refine ⟨hbudget, ?_⟩
          have htail := model.sorted.drop (i := index.val)
          rw [href] at htail
          have hless : compareGround wanted pair.1 = .lt := hcompare.symm
          have hnone := lookup_none_below _ wanted fun row hmem =>
            (List.mem_cons.1 hmem).elim (fun he => by simpa only [he] using hless)
              (fun hm => lt_trans hless ((List.pairwise_cons.1 htail).1 row hm))
          rw [href] at hlook
          rw [← hlook, hnone]
          trivial
        | Equal =>
          rw [WP.spec_ok]
          have he : wanted = pair.1 := (compareGround_eq _ _).1 hcompare.symm
          refine ⟨hbudget, ?_⟩
          rw [← hlook, href, lookup_cons_eq, ite_eq_left he]
          exact hp.2.rebase hbudget
        | Greater =>
          have hne : wanted ≠ pair.1 := by
            intro he
            have heq := (compareGround_eq _ _).2 he
            rw [heq] at hcompare
            contradiction
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨later, hlater⟩
          have hl : later.val = index.val + 1 := by scalar_tac
          refine ⟨by scalar_tac, hbudget, ?_, by omega⟩
          rw [hl]
          rw [href, lookup_cons_eq, ite_eq_right hne] at hlook
          exact hlook
    · rename_i hge
      have he : index.val = model.rows.length := by
        have hlen := hrows.length_eq
        scalar_tac
      rw [he, List.drop_length, List.lookup_nil] at hlook
      rw [WP.spec_ok]
      exact ⟨hb, by rw [← hlook]; trivial⟩
  · exact ⟨by simp, Budget.refl arena fuel hinv, by simp [RwLog.Optimized.GroundCanonicalMaps.Map.lookup]⟩

/-- Checked native lookup on decoded rows agrees with the proved map lookup.
The returned value remains represented by its original arena handle. -/
theorem lookup_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32)
    (arena : store.Store) (rows : Slice canonical_map.Entry) (query : store.TermId)
    (depth fuel : Usize) (model : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm) (wanted : GTerm)
    (hnames : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hrows : RowsAt nm ranks arena.nodes.val rows.val model.rows)
    (hquery : RankedAt nm ranks arena.nodes.val query.val wanted) :
    canonical_map.lookup_rows arena rows query ranks depth fuel ⦃ out s f =>
      Budget arena s fuel f ∧ LookupCheck nm ranks s.nodes.val (model.lookup wanted) out ⦄ :=
  lookup_loop_spec nm ranks arena rows query depth fuel model wanted hnames hinv hroom hrows hquery

end RwLogVerified.CanonicalMap
