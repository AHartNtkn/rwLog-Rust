import RwLogVerified.CanonicalMap.Lookup
import RwLogVerified.CanonicalMap.Read

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.CanonicalMap

def EntryShape (nodes : List store.Node) (symbols : canonical_map.Symbols)
    (applied : store.TermId) (entry : canonical_map.Entry) : Prop :=
  ∃ pair keyPrefix,
    OperandAt nodes applied symbols.cons pair ∧
    nodes[pair.val]? = some (.App keyPrefix entry.value) ∧
    OperandAt nodes keyPrefix symbols.pair entry.key

theorem OperandAt.unique {nodes : List store.Node} {applied : store.TermId} {expected : U32}
    {a b : store.TermId} (ha : OperandAt nodes applied expected a)
    (hb : OperandAt nodes applied expected b) : a = b := by
  obtain ⟨ha, hx, _⟩ := ha
  obtain ⟨hb, hy, _⟩ := hb
  rw [hx] at hy
  cases hy
  rfl

theorem EntryShape.unique {nodes : List store.Node} {symbols : canonical_map.Symbols}
    {applied : store.TermId} {a b : canonical_map.Entry} (ha : EntryShape nodes symbols applied a)
    (hb : EntryShape nodes symbols applied b) : a = b := by
  obtain ⟨pair₁, key₁, hp₁, hn₁, hk₁⟩ := ha
  obtain ⟨pair₂, key₂, hp₂, hn₂, hk₂⟩ := hb
  have hp := hp₁.unique hp₂
  subst pair₂
  rw [hn₁] at hn₂
  have ⟨hk, hv⟩ := store.Node.App.inj (Option.some.inj hn₂)
  subst key₂
  have he := hk₁.unique hk₂
  cases a
  cases b
  cases hv
  cases he
  rfl

def DecodedEntry (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (symbols : canonical_map.Symbols) (applied : store.TermId) : Prop :=
  ∃ entry pair, EntryShape nodes symbols applied entry ∧ EntryAt nm ranks nodes entry pair

def EntryCheck (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (symbols : canonical_map.Symbols) (applied : store.TermId) :
    core.result.Result canonical_map.Entry canonical_map.Error → Prop
  | .Ok entry => EntryShape nodes symbols applied entry ∧ ∃ pair, EntryAt nm ranks nodes entry pair
  | .Err .CapacityLimit => True
  | .Err _ => ¬DecodedEntry nm ranks nodes symbols applied

private theorem decoded_entry_shape {nm : Option Nat → Sym} {ranks : Slice U32}
    {nodes : List store.Node} {symbols : canonical_map.Symbols} {applied pair : store.TermId}
    (hp : OperandAt nodes applied symbols.cons pair)
    (h : DecodedEntry nm ranks nodes symbols applied) :
    ∃ entry keyPrefix, nodes[pair.val]? = some (.App keyPrefix entry.value) ∧
      OperandAt nodes keyPrefix symbols.pair entry.key ∧ ∃ pair, EntryAt nm ranks nodes entry pair := by
  obtain ⟨entry, value, ⟨pair', keyPrefix, hp', he, hk⟩, hvalue⟩ := h
  have heq := hp.unique hp'
  subst pair'
  exact ⟨entry, keyPrefix, he, hk, value, hvalue⟩

private theorem no_decoded_entry_node {nm : Option Nat → Sym} {ranks : Slice U32}
    {nodes : List store.Node} {symbols : canonical_map.Symbols} {applied pair : store.TermId}
    (hp : OperandAt nodes applied symbols.cons pair)
    (hn : ∀ head tail, nodes[pair.val]? ≠ some (.App head tail)) :
    ¬DecodedEntry nm ranks nodes symbols applied := by
  intro h
  obtain ⟨entry, head, hh, _⟩ := decoded_entry_shape hp h
  exact hn head entry.value hh

theorem decode_entry_spec (nm : Option Nat → Sym) (ranks : Slice U32) (s : store.Store)
    (applied : store.TermId) (symbols : canonical_map.Symbols) (depth fuel : Usize)
    (hinv : Inv s) (hroom : Room s fuel.val) :
    canonical_map.decode_entry s applied ranks symbols depth fuel ⦃ out t f =>
      Budget s t fuel f ∧ EntryCheck nm ranks s.nodes.val symbols applied out ⦄ := by
  unfold canonical_map.decode_entry
  step with operand_spec s applied symbols.cons fuel hinv hroom as ⟨o, s₁, f₁, hb₁, hp⟩
  cases o with
  | Err error =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
    refine ⟨hb₁, ?_⟩
    cases error <;> simp only [EntryCheck, OperandCheck] at hp ⊢
    · rintro ⟨_, _, ⟨pair, _, hp', _, _⟩, _⟩
      exact hp pair hp'
    · rintro ⟨_, _, ⟨pair, _, hp', _, _⟩, _⟩
      exact hp pair hp'
  | Ok pair =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with inspect_spec s₁ pair f₁ hb₁.inv (hb₁.room hroom) as ⟨o', s₂, f₂, hb₂, he⟩
    have hb := hb₁.trans hb₂
    rw [he, hb₁.nodes]
    by_cases hz : f₁.val = 0
    · rw [ite_eq_left hz]
      simp [residual_same, WP.spec_ok, hb, EntryCheck]
    · rw [ite_eq_right hz]
      cases hnode : s.nodes.val[pair.val]? with
      | none =>
        simp only [residual_same, bind_ok, WP.spec_ok]
        exact ⟨hb, no_decoded_entry_node hp (by simp [hnode])⟩
      | some raw =>
        simp only [bind_ok]
        cases raw with
        | V0 | VL _ | VR _ | Sym _ | Nil =>
          rw [WP.spec_ok]
          exact ⟨hb, no_decoded_entry_node hp (by simp [hnode])⟩
        | App keyPrefix value =>
          step with operand_spec s₂ keyPrefix symbols.pair f₂ hb.inv (hb.room hroom)
            as ⟨k, s₃, f₃, hb₃, hk⟩
          rw [hb.nodes] at hk
          have hb' := hb.trans hb₃
          cases k with
          | Err error =>
            simp only [residual_same, bind_ok, WP.spec_ok]
            refine ⟨hb', ?_⟩
            have bad (hbad : ∀ id, ¬OperandAt s.nodes.val keyPrefix symbols.pair id) :
                ¬DecodedEntry nm ranks s.nodes.val symbols applied := by
              intro h
              obtain ⟨row, pre, hpre, hkey, _⟩ := decoded_entry_shape hp h
              rw [hnode] at hpre
              have h := (store.Node.App.inj (Option.some.inj hpre)).1
              rw [← h] at hkey
              exact hbad row.key hkey
            cases error <;> simp only [EntryCheck, OperandCheck] at hk ⊢
            · exact bad hk
            · exact bad hk
          | Ok key =>
            simp only [bind_ok]
            have shape : EntryShape s.nodes.val symbols applied ⟨key, value⟩ :=
              ⟨pair, keyPrefix, hp, hnode, hk⟩
            have badL (hn : ¬HasRanked nm ranks s.nodes.val key) :
                ¬DecodedEntry nm ranks s.nodes.val symbols applied := by
              rintro ⟨raw, pair, hs, hrow⟩
              have he := hs.unique shape
              subst raw
              exact hn ⟨_, hrow.1⟩
            have badR (hn : ¬HasRanked nm ranks s.nodes.val value) :
                ¬DecodedEntry nm ranks s.nodes.val symbols applied := by
              rintro ⟨raw, pair, hs, hrow⟩
              have he := hs.unique shape
              subst raw
              exact hn ⟨_, hrow.2⟩
            step with ground_spec nm ranks s₃ key depth f₃ hb'.inv (hb'.room hroom)
              as ⟨okey, s₄, f₄, hb₄, hkey⟩
            rw [hb'.nodes] at hkey
            have hb'' := hb'.trans hb₄
            cases okey with
            | Err error =>
              simp only [residual_same, bind_ok, WP.spec_ok]
              refine ⟨hb'', ?_⟩
              cases error <;> simp only [EntryCheck, GroundCheck] at hkey ⊢
              · exact badL hkey
              · exact badL hkey
            | Ok validated =>
              simp only [bind_ok]
              step with ground_spec nm ranks s₄ value depth f₄ hb''.inv (hb''.room hroom)
                as ⟨ovalue, s₅, f₅, hb₅, hvalue⟩
              rw [hb''.nodes] at hvalue
              have hbfinal := hb''.trans hb₅
              cases ovalue with
              | Err error =>
                simp only [residual_same, bind_ok, WP.spec_ok]
                refine ⟨hbfinal, ?_⟩
                cases error <;> simp only [EntryCheck, GroundCheck] at hvalue ⊢
                · exact badR hvalue
                · exact badR hvalue
              | Ok validated =>
                simp only [bind_ok, WP.spec_ok]
                obtain ⟨layoutKey, hlayoutKey⟩ := hkey
                obtain ⟨layoutValue, hlayoutValue⟩ := hvalue
                exact ⟨hbfinal, shape, (layoutKey, layoutValue), hlayoutKey, hlayoutValue⟩


inductive RawRows (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (symbols : canonical_map.Symbols) : store.TermId → List Pair → Prop where
  | nil {root : store.TermId} :
      nodes[root.val]? = some (.Sym symbols.nil) → RawRows nm ranks nodes symbols root []
  | cons {root applied tail : store.TermId} {row : canonical_map.Entry} {pair : Pair} {rest : List Pair} :
      nodes[root.val]? = some (.App applied tail) →
      EntryShape nodes symbols applied row → EntryAt nm ranks nodes row pair →
      RawRows nm ranks nodes symbols tail rest → RawRows nm ranks nodes symbols root (pair :: rest)

theorem RankedAt.same {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {id : Nat} {a b : GTerm} (ha : RankedAt nm ranks nodes id a) (hb : RankedAt nm ranks nodes id b) :
    a = b := by
  have he := ha.repr.unique hb.repr
  have h := congrArg (Term.bind (fun _ : Nat => (Term.sym "" : GTerm))) he
  simpa using h

theorem EntryAt.same {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {row : canonical_map.Entry} {a b : Pair} (ha : EntryAt nm ranks nodes row a)
    (hb : EntryAt nm ranks nodes row b) : a = b :=
  Prod.ext (ha.1.same hb.1) (ha.2.same hb.2)

private theorem raw_nil {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root : store.TermId} {values : List Pair}
    (hn : nodes[root.val]? = some (.Sym symbols.nil)) :
    RawRows nm ranks nodes symbols root values ↔ values = [] := by
  constructor
  · intro h
    cases h with
    | nil _ => rfl
    | cons hnode _ _ _ => rw [hn] at hnode; cases hnode
  · rintro rfl
    exact .nil hn

private theorem raw_cons {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root applied tail : store.TermId}
    {row : canonical_map.Entry} {entry : Pair} {values : List Pair}
    (hn : nodes[root.val]? = some (.App applied tail))
    (hshape : EntryShape nodes symbols applied row) (hentry : EntryAt nm ranks nodes row entry) :
    RawRows nm ranks nodes symbols root values ↔
      ∃ rest, values = entry :: rest ∧ RawRows nm ranks nodes symbols tail rest := by
  constructor
  · intro h
    cases h with
    | nil hnode => rw [hn] at hnode; cases hnode
    | @cons _ inp next another item rest hnode hshape' hentry' htail =>
      rw [hn] at hnode
      cases hnode
      have hrow := hshape'.unique hshape
      subst another
      have hpair := hentry'.same hentry
      exact ⟨rest, by rw [hpair], htail⟩
  · rintro ⟨rest, rfl, htail⟩
    exact .cons hn hshape hentry htail

private theorem raw_not_symbol {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root : store.TermId} {values : List Pair} {symbol : U32}
    (hn : nodes[root.val]? = some (.Sym symbol)) (hne : symbol ≠ symbols.nil) :
    ¬RawRows nm ranks nodes symbols root values := by
  intro h
  cases h with
  | nil hh => rw [hn] at hh; cases hh; exact hne rfl
  | cons hh _ _ _ => rw [hn] at hh; cases hh

private theorem raw_not_node {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root : store.TermId} {values : List Pair}
    (hn : nodes[root.val]? ≠ some (.Sym symbols.nil))
    (ha : ∀ head tail, nodes[root.val]? ≠ some (.App head tail)) :
    ¬RawRows nm ranks nodes symbols root values := by
  intro h
  cases h with
  | nil hh => exact hn hh
  | cons hh _ _ _ => exact ha _ _ hh

private theorem raw_not_entry {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root applied tail : store.TermId} {values : List Pair}
    (hn : nodes[root.val]? = some (.App applied tail))
    (hbad : ¬DecodedEntry nm ranks nodes symbols applied) :
    ¬RawRows nm ranks nodes symbols root values := by
  intro h
  cases h with
  | nil hnode => rw [hn] at hnode; cases hnode
  | cons hnode hshape hentry _ =>
    rw [hn] at hnode
    cases hnode
    exact hbad ⟨_, _, hshape, hentry⟩

private def Continuation (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (symbols : canonical_map.Symbols) (root pending : store.TermId) (prior : List Pair) : Prop :=
  ∀ values, RawRows nm ranks nodes symbols root values ↔
    ∃ rest, values = prior ++ rest ∧ RawRows nm ranks nodes symbols pending rest

private theorem Continuation.next {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root pending applied tail : store.TermId} {prior : List Pair}
    {raw : canonical_map.Entry} {entry : Pair}
    (h : Continuation nm ranks nodes symbols root pending prior)
    (hn : nodes[pending.val]? = some (.App applied tail))
    (hs : EntryShape nodes symbols applied raw) (he : EntryAt nm ranks nodes raw entry) :
    Continuation nm ranks nodes symbols root tail (prior ++ [entry]) := by
  intro values
  rw [h]
  constructor
  · rintro ⟨remaining, rfl, hremaining⟩
    obtain ⟨suffix, rfl, htail⟩ := (raw_cons hn hs he).1 hremaining
    exact ⟨suffix, by simp, htail⟩
  · rintro ⟨suffix, rfl, htail⟩
    exact ⟨entry :: suffix, by simp, (raw_cons hn hs he).2 ⟨suffix, rfl, htail⟩⟩

private def PreviousAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (pairs : List Pair) (previous : Option store.TermId) : Prop :=
  match pairs.getLast?, previous with
  | none, none => True
  | some pair, some id => RankedAt nm ranks nodes id.val pair.1
  | _, _ => False

private theorem lt_trans {x y z : GTerm}
    (h₁ : RwLog.Optimized.GroundCanonicalMaps.compareGround x y = .lt)
    (h₂ : RwLog.Optimized.GroundCanonicalMaps.compareGround y z = .lt) :
    RwLog.Optimized.GroundCanonicalMaps.compareGround x z = .lt := by
  open RwLog.Optimized.GroundCanonicalMaps in
  exact (compareGround_lt _ _).2 (structuralLT_trans ((compareGround_lt _ _).1 h₁)
    ((compareGround_lt _ _).1 h₂))

private theorem sorted_snoc {prior : List Pair} {last entry : Pair}
    (h : RwLog.Optimized.GroundCanonicalMaps.Sorted prior)
    (hl : prior.getLast? = some last)
    (hc : RwLog.Optimized.GroundCanonicalMaps.keyLT last entry) :
    RwLog.Optimized.GroundCanonicalMaps.Sorted (prior ++ [entry]) := by
  obtain ⟨earlier, he⟩ := List.getLast?_eq_some_iff.1 hl
  have hs : RwLog.Optimized.GroundCanonicalMaps.Sorted (earlier ++ [last]) := he ▸ h
  refine List.pairwise_append.2 ⟨h, by simp, ?_⟩
  intro row hm value hvalue
  rw [List.mem_singleton] at hvalue
  subst value
  rw [he, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact lt_trans ((List.pairwise_append.1 hs).2.2 row hm last List.mem_cons_self) hc
  · exact hc

private theorem not_sorted_next {prior : List Pair} {last entry : Pair} {suffix : List Pair}
    (hl : prior.getLast? = some last)
    (hc : ¬RwLog.Optimized.GroundCanonicalMaps.keyLT last entry) :
    ¬RwLog.Optimized.GroundCanonicalMaps.Sorted (prior ++ entry :: suffix) := by
  intro h
  obtain ⟨earlier, hprior⟩ := List.getLast?_eq_some_iff.1 hl
  have hm : last ∈ prior := by rw [hprior]; exact List.mem_append_right _ List.mem_cons_self
  exact hc ((List.pairwise_append.1 h).2.2 last hm entry List.mem_cons_self)

def CanonicalAt (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (symbols : canonical_map.Symbols) (root : store.TermId) : Prop :=
  ∃ model : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm,
    RawRows nm ranks nodes symbols root model.rows

def DecodeCheck (nm : Option Nat → Sym) (ranks : Slice U32) (nodes : List store.Node)
    (symbols : canonical_map.Symbols) (root : store.TermId) :
    core.result.Result (Vec canonical_map.Entry) canonical_map.Error → Prop
  | .Ok entries => ∃ model : RwLog.Optimized.GroundCanonicalMaps.Map GTerm GTerm,
    RawRows nm ranks nodes symbols root model.rows ∧ RowsAt nm ranks nodes entries.val model.rows
  | .Err .CapacityLimit => True
  | .Err _ => ¬CanonicalAt nm ranks nodes symbols root


private theorem no_canonical {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {symbols : canonical_map.Symbols} {root pending : store.TermId} {prior : List Pair}
    (h : Continuation nm ranks nodes symbols root pending prior)
    (hbad : ∀ values, ¬RawRows nm ranks nodes symbols pending values) :
    ¬CanonicalAt nm ranks nodes symbols root := by
  rintro ⟨map, hmap⟩
  obtain ⟨rest, _, hrest⟩ := (h map.rows).1 hmap
  exact hbad rest hrest

private theorem previous_snoc {nm : Option Nat → Sym} {ranks : Slice U32} {nodes : List store.Node}
    {pairs : List Pair} {pair : Pair} {id : store.TermId} (h : RankedAt nm ranks nodes id.val pair.1) :
    PreviousAt nm ranks nodes (pairs ++ [pair]) (some id) := by
  simpa [PreviousAt, List.getLast?_append] using h

private structure DecodeState (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (fuel : Usize) (state : store.Store × store.TermId × Usize × Vec canonical_map.Entry ×
      Option store.TermId) : Prop where
  budget : Budget arena state.1 fuel state.2.2.1
  bounded : state.2.2.2.1.val.length ≤ limits.rows.val
  parsed : ∃ prior,
    RowsAt nm ranks arena.nodes.val state.2.2.2.1.val prior ∧
    RwLog.Optimized.GroundCanonicalMaps.Sorted prior ∧
    PreviousAt nm ranks arena.nodes.val prior state.2.2.2.2 ∧
    Continuation nm ranks arena.nodes.val symbols root state.2.1 prior

private theorem decode_loop_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (fuel : Usize) (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max) :
    canonical_map.decode_rows_loop arena root ranks symbols limits fuel (Vec.new canonical_map.Entry) none
      ⦃ out s f => Budget arena s fuel f ∧ DecodeCheck nm ranks arena.nodes.val symbols root out ⦄ := by
  unfold canonical_map.decode_rows_loop
  apply loop.spec_decr_nat (fun state : store.Store × store.TermId × Usize × Vec canonical_map.Entry ×
      Option store.TermId => state.2.1.val) (DecodeState nm ranks arena root symbols limits fuel)
  · rintro ⟨s, term, f, rows, previous⟩ ⟨hb, hrows, prior, hprior, hsorted, hp, hr⟩
    unfold canonical_map.decode_rows_loop.body
    dsimp only at hb hrows hprior hp hr ⊢
    step with inspect_spec s term f hb.inv (hb.room hroom) as ⟨out, s₁, f₁, hb₁, he⟩
    have hbudget := hb.trans hb₁
    rw [he, hb.nodes]
    by_cases hz : f.val = 0
    · rw [ite_eq_left hz]
      simp [core.result.Result.Insts.CoreOpsTry.branch, residual_same, WP.spec_ok, hbudget, DecodeCheck]
    · rw [ite_eq_right hz]
      cases hn : arena.nodes.val[term.val]? with
      | none =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
        exact ⟨hbudget, no_canonical hr (fun _ => raw_not_node (by simp [hn]) (by simp [hn]))⟩
      | some node =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        cases node with
        | V0 | VL _ | VR _ | Nil =>
          rw [WP.spec_ok]
          exact ⟨hbudget, no_canonical hr (fun _ => raw_not_node (by simp [hn]) (by simp [hn]))⟩
        | Sym found =>
          dsimp only
          split
          · rename_i hnil
            subst found
            rw [WP.spec_ok]
            refine ⟨hbudget, ⟨⟨prior, hsorted⟩, ?_, hprior⟩⟩
            exact (hr prior).2 ⟨[], by simp, .nil hn⟩
          · rename_i he
            rw [WP.spec_ok]
            exact ⟨hbudget, no_canonical hr (fun _ => raw_not_symbol hn he)⟩
        | App applied tail =>
          dsimp only
          split
          · rw [WP.spec_ok]
            exact ⟨hbudget, trivial⟩
          · rename_i hfull
            have hpush : rows.val.length < Usize.max := by scalar_tac
            have hlimit : rows.val.length + 1 ≤ limits.rows.val := by scalar_tac
            have htail : tail.val < term.val := (hinv.shape.fits term.val _ hn).2
            step with decode_entry_spec nm ranks s₁ applied symbols limits.depth f₁
              hbudget.inv (hbudget.room hroom) as ⟨res, s₂, f₂, hb₂, hentry⟩
            rw [hbudget.nodes] at hentry
            have hb' := hbudget.trans hb₂
            cases res with
            | Err error =>
              simp only [residual_same, bind_ok, WP.spec_ok]
              refine ⟨hb', ?_⟩
              cases error <;> simp only [EntryCheck, DecodeCheck] at hentry ⊢
              · exact no_canonical hr (fun _ => raw_not_entry hn hentry)
              · exact no_canonical hr (fun _ => raw_not_entry hn hentry)
            | Ok row =>
              simp only [bind_ok]
              obtain ⟨shape, pair, hat⟩ := hentry
              have next (t : store.Store) (fnext : Usize) (nextRows : Vec canonical_map.Entry)
                  (hbt : Budget arena t fuel fnext) (hmore : nextRows.val = rows.val ++ [row])
                  (hsorted' : RwLog.Optimized.GroundCanonicalMaps.Sorted (prior ++ [pair])) :
                  DecodeState nm ranks arena root symbols limits fuel (t, tail, fnext, nextRows, some row.key) ∧
                    tail.val < term.val := by
                refine ⟨⟨hbt, ?_, ?_⟩, htail⟩
                · simpa [hmore] using hlimit
                · refine ⟨prior ++ [pair], ?_, hsorted', previous_snoc hat.1, hr.next hn shape hat⟩
                  rw [hmore]
                  exact List.rel_append hprior (.cons hat .nil)
              cases previous with
              | none =>
                have hnil : prior = [] := by
                  cases he : prior.getLast? with
                  | none => exact List.getLast?_eq_none_iff.1 he
                  | some item => simp [PreviousAt, he] at hp
                step with Vec.push_spec rows row hpush as ⟨pushed, hmore⟩
                exact next s₂ f₂ pushed hb' hmore (by simp [hnil])
              | some last =>
                cases hlast : prior.getLast? with
                | none => simp [PreviousAt, hlast] at hp
                | some old =>
                  have hlastAt : RankedAt nm ranks arena.nodes.val last.val old.1 := by
                    simpa only [PreviousAt, hlast] using hp
                  step with compare_spec ranks hname s₂ last row.key limits.depth f₂ hb'.inv (hb'.room hroom)
                    (hlastAt.rebase hb') (hat.1.rebase hb') as ⟨co, s₃, f₃, hb₃, hco⟩
                  have hbtotal := hb'.trans hb₃
                  cases co with
                  | Err err =>
                    have heq : err = .CapacityLimit := hco
                    subst err
                    simp only [residual_same, bind_ok, WP.spec_ok]
                    exact ⟨hbtotal, trivial⟩
                  | Ok ord =>
                    simp only [bind_ok]
                    change order ord = RwLog.Optimized.GroundCanonicalMaps.compareGround old.1 pair.1 at hco
                    cases ord with
                    | Less =>
                      simp only [bind_ok, ↓reduceIte]
                      step with Vec.push_spec rows row hpush as ⟨pushed, hmore⟩
                      exact next s₃ f₃ pushed hbtotal hmore (sorted_snoc hsorted hlast hco.symm)
                    | Equal | Greater =>
                      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                      refine ⟨hbtotal, ?_⟩
                      intro hc
                      obtain ⟨model, hmodel⟩ := hc
                      obtain ⟨leftover, hlist, hleftover⟩ := (hr model.rows).1 hmodel
                      obtain ⟨suffix, rfl, _⟩ := (raw_cons hn shape hat).1 hleftover
                      have hne : ¬RwLog.Optimized.GroundCanonicalMaps.keyLT old pair := by
                        intro h
                        change RwLog.Optimized.GroundCanonicalMaps.compareGround old.1 pair.1 = .lt at h
                        rw [h] at hco
                        cases hco
                      exact not_sorted_next hlast hne (hlist ▸ model.sorted)
  · exact ⟨Budget.refl arena fuel hinv, by simp, ⟨[], .nil, .nil, trivial, by simp [Continuation]⟩⟩

theorem decode_rows_spec (nm : Option Nat → Sym) (ranks : Slice U32) (arena : store.Store)
    (root : store.TermId) (symbols : canonical_map.Symbols) (limits : canonical_map.Limits)
    (fuel : Usize) (hname : RankedSymbols nm ranks) (hinv : Inv arena) (hroom : Room arena fuel.val)
    (hcap : limits.rows.val < Usize.max) :
    canonical_map.decode_rows arena root ranks symbols limits fuel ⦃ out s f =>
      Budget arena s fuel f ∧ DecodeCheck nm ranks arena.nodes.val symbols root out ⦄ :=
  decode_loop_spec nm ranks arena root symbols limits fuel hname hinv hroom hcap

end RwLogVerified.CanonicalMap
