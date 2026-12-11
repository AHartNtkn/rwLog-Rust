import RwLogVerified.GuardedClosure
import RwLogVerified.FinitePlan

/-! The guarded native table computes the source relation through the
common ordered dictionary used for its seeds, guard, and answers. -/

open Aeneas Aeneas.Std Result
open alloc.vec rwlog_core RwLog
open RwLog.Optimized.FiniteJoinPlan (GroundRows GroundPair rowPairs)
open RwLogVerified.FiniteClosure (Fact Within decodeFact)

namespace RwLogVerified.GuardedSource

open FinitePlan (VerticesAt FactsAt FactAt decode facts_decode)
open RwLog.Optimized.GuardedClosure (Derives Recognized)

private theorem within_facts {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {facts : List Fact} {rows : GroundRows}
    (hv : VerticesAt nm nodes handles terms) (hf : FactsAt terms facts rows) :
    ∀ pair ∈ facts, Within handles.length pair := by
  intro pair hm
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  have hRow : i < rows.length := hf.length_eq ▸ hi
  have hAt := FactsAt.at_index hf i pair rows[i] (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)
    (List.getElem?_eq_getElem hRow)
  exact ⟨hv.length.symm ▸ (List.getElem?_eq_some_iff.mp hAt.1).1,
    hv.length.symm ▸ (List.getElem?_eq_some_iff.mp hAt.2).1⟩

private theorem decode_forward {terms : List GTerm} {seeds guards : List Fact}
    {base filter : GroundRows} (hSeed : FactsAt terms seeds base) (hGuard : FactsAt terms guards filter)
    {pair : Fact} (h : GuardedClosure.Reach seeds guards pair) :
    Derives (rowPairs base) (rowPairs filter) (decodeFact (decode terms) pair) := by
  induction h with
  | seed hp =>
    apply Derives.seed
    change decodeFact (decode terms) _ ∈ base
    rw [← facts_decode hSeed]
    exact List.mem_map.mpr ⟨_, hp, rfl⟩
  | @join x y z _ _ hg left right =>
    apply Derives.join left right
    change decodeFact (decode terms) (x, z) ∈ filter
    rw [← facts_decode hGuard]
    exact List.mem_map.mpr ⟨_, hg, rfl⟩

private theorem decode_backward {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {seeds guards : List Fact}
    {base filter : GroundRows} (hv : VerticesAt nm nodes handles terms)
    (hSeed : FactsAt terms seeds base) (hGuard : FactsAt terms guards filter)
    {pair : GroundPair} (h : Derives (rowPairs base) (rowPairs filter) pair) :
    ∃ ids, GuardedClosure.Reach seeds guards ids ∧ decodeFact (decode terms) ids = pair := by
  have hCarrier {p : Fact} (hp : GuardedClosure.Reach seeds guards p) : Within handles.length p :=
    Derives.carrier (U := {i : Usize | i.val < handles.length}) (within_facts hv hSeed) hp
  have hValidGuard := within_facts hv hGuard
  induction h with
  | seed hBase =>
    change _ ∈ base at hBase
    rw [← facts_decode hSeed] at hBase
    obtain ⟨ids, hi, he⟩ := List.mem_map.mp hBase
    exact ⟨ids, .seed hi, he⟩
  | @join x y z _ _ hFilter hLeft hRight =>
    obtain ⟨⟨a, b⟩, hl, hxl⟩ := hLeft
    obtain ⟨⟨c, d⟩, hr, hyr⟩ := hRight
    have hB : Within handles.length (a, b) := hCarrier hl
    have hD : Within handles.length (c, d) := hCarrier hr
    have hMid : b = c := FinitePlan.decode_injective hv b c hB.2 hD.1
      ((congrArg Prod.snd hxl).trans (congrArg Prod.fst hyr).symm)
    subst c
    change (x, z) ∈ filter at hFilter
    rw [← facts_decode hGuard] at hFilter
    obtain ⟨⟨u, v⟩, hRow, hUV⟩ := List.mem_map.mp hFilter
    have hG := hValidGuard (u, v) hRow
    have hx : decode terms a = x := congrArg Prod.fst hxl
    have hz : decode terms d = z := congrArg Prod.snd hyr
    have he : decodeFact (decode terms) (a, d) = (x, z) := Prod.ext hx hz
    have hu : a = u := FinitePlan.decode_injective hv a u hB.1 hG.1
      ((congrArg Prod.fst he).trans (congrArg Prod.fst hUV).symm)
    have hv' : d = v := FinitePlan.decode_injective hv d v hD.2 hG.2
      ((congrArg Prod.snd he).trans (congrArg Prod.snd hUV).symm)
    subst u
    subst v
    exact ⟨(a, d), .join hl hr hRow, he⟩

theorem table_source_exact {nm : Option Nat → Sym} {nodes : List store.Node}
    {handles : List store.TermId} {terms : List GTerm} {seeds guards : List Fact}
    {base filter : GroundRows} {P : Program} {query : Rel} {table : guarded_closure.Table}
    (hv : VerticesAt nm nodes handles terms) (hSeed : FactsAt terms seeds base)
    (hGuard : FactsAt terms guards filter) (hSource : Recognized P query base filter)
    (hTable : GuardedClosure.TableAt handles.length seeds guards table)
    (hComplete : table.pivot.val = table.queue.val.length) :
    {p | p ∈ table.queue.val.map (decodeFact (decode terms))} = P.pairs query := by
  rw [RwLog.Optimized.GuardedClosure.source_exact hSource]
  ext pair
  constructor
  · intro hp
    obtain ⟨raw, hr, rfl⟩ := List.mem_map.mp hp
    exact decode_forward hSeed hGuard ((hTable.exact hComplete raw).mp hr)
  · intro hp
    obtain ⟨raw, hr, he⟩ := decode_backward hv hSeed hGuard hp
    exact List.mem_map.mpr ⟨raw, (hTable.exact hComplete raw).mpr hr, he⟩

structure Description where
  terms : List GTerm
  seeds : List Fact
  guards : List Fact
  base : GroundRows
  filter : GroundRows

structure CursorAt (nm : Option Nat → Sym) (P : Program) (query : Rel)
    (description : Description) (cursor : guarded_source.Cursor) : Prop where
  arena : Inv cursor.arena
  vertices : VerticesAt nm cursor.arena.nodes.val cursor.vertices.val description.terms
  seeds : FactsAt description.terms description.seeds description.base
  guard : FactsAt description.terms description.guards description.filter
  source : Recognized P query description.base description.filter
  table : GuardedClosure.TableAt cursor.vertices.val.length description.seeds description.guards cursor.table

def Observes (nm : Option Nat → Sym) (P : Program) (query : Rel) (description : Description)
    (before : guarded_source.Cursor) (limit : Nat) (out : guarded_source.Observation) : Prop :=
  out.cells.val ≤ limit ∧
  (∃ progress : guarded_closure.Progress,
    GuardedClosure.ProgressAt before.vertices.val.length description.seeds description.guards
      before.table limit progress ∧ out.cells = progress.cells) ∧
  match out.report with
  | .Pending next =>
    CursorAt nm P query description next ∧ next.arena = before.arena ∧ next.vertices = before.vertices ∧
      out.cells.val = limit
  | .Complete answers arena =>
    Inv arena ∧ Extends before.arena arena ∧ rustAnswerPairs nm arena P.sorts.interp answers = P.pairs query

/-- A pending observation retains the source and resumes the same cell
cursor. A completed observation publishes the original query relation. -/
theorem advance_spec {nm : Option Nat → Sym} {P : Program} {query : Rel} {description : Description}
    (before : guarded_source.Cursor) (limit : Usize) (h : CursorAt nm P query description before)
    (hr : Room before.arena 1) :
    before.advance limit ⦃ Observes nm P query description before limit.val ⦄ := by
  unfold guarded_source.Cursor.advance
  step with GuardedClosure.advance_spec before.table limit h.table as ⟨progress, hp⟩
  cases hdone : progress.complete with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hp.cells_bound, ⟨progress, hp, rfl⟩,
      ⟨h.arena, h.vertices, h.seeds, h.guard, h.source, hp.table⟩, rfl, rfl, hp.paused hdone⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    step with alloc_spec before.arena .Nil h.arena trivial hr as ⟨nil, arena, hi, _, _, more, hn, hnil⟩
    step with GuardedClosure.published_spec progress.table as ⟨facts, hFacts⟩
    have hv : VerticesAt nm arena.nodes.val before.vertices.deref.val description.terms := by
      rw [hn]
      simpa [Vec.deref] using h.vertices.append_nodes more
    have hb (f : Fact) (hf : f ∈ facts.val) : Within before.vertices.deref.val.length f := by
      rw [hFacts] at hf
      simpa [Vec.deref] using hp.table.worklist.bounded f hf
    step with FinitePlan.make_answers_pairs arena before.vertices.deref facts nil description.terms
      P.sorts.interp hv hnil hb as ⟨answers, hAnswer⟩
    refine ⟨hp.cells_bound, ⟨progress, hp, rfl⟩, hi, ⟨more, hn⟩, ?_⟩
    rw [hAnswer, hFacts]
    exact table_source_exact h.vertices h.seeds h.guard h.source hp.table (hp.complete.mp hdone)

open FinitePlan (GroundMemo groundMemo_empty readFactsBudget readFactsSlots readFactsSlots_le_budget)
open RwLog.Optimized.GuardedClosure (Body)

def prepareBudget (arena : store.Store) (P : Program) : Rel → Nat
  | .call key =>
    match P.body key with
    | .or base (.and (.seq (.call _) (.call _)) filter) =>
      1 + readFactsBudget arena.nodes.val.length base + readFactsBudget arena.nodes.val.length filter
    | _ => 0
  | _ => 0

def PreparedAt (nm : Option Nat → Sym) (P : Program) (query : Rel) (initial : store.Store)
    (capacity : Usize) : guarded_source.Prepare → Prop
  | .Ready cursor =>
    (∃ description, CursorAt nm P query description cursor) ∧
      cursor.arena.nodes.val = initial.nodes.val ∧
      cursor.arena.ticks.val ≤ initial.ticks.val + prepareBudget initial P query ∧
      Room cursor.arena 1 ∧ cursor.table.pivot.val = 0 ∧ cursor.table.partner.val = 0
  | .Unsupported arena =>
    Inv arena ∧ arena.nodes.val = initial.nodes.val ∧
      arena.ticks.val ≤ initial.ticks.val + prepareBudget initial P query
  | .CapacityLimit arena =>
    Inv arena ∧ arena.nodes.val = initial.nodes.val ∧
      arena.ticks.val ≤ initial.ticks.val + prepareBudget initial P query ∧
      ∃ vertices, ¬ FiniteClosure.HasCapacity vertices capacity.val

private theorem room_slots (arena : store.Store) (q : Rel)
    (hr : Room arena (readFactsBudget arena.nodes.val.length q)) :
    (Vec.new Fact).val.length + readFactsSlots q ≤ Usize.max := by
  have := readFactsSlots_le_budget arena.nodes.val.length q
  simp only [Vec.from_val, List.length_nil, Nat.zero_add]
  unfold Room at hr
  omega

private theorem read_plan_spec {nm : Option Nat → Sym} {names : Nat → Name}
    (hNm : Function.Injective nm) (arena : store.Store) (P : Program) (key : Name)
    (base filter : Rel) (seedExpr guardExpr : eval.Expr) (capacity : Usize)
    (hi : Inv arena) (hBody : P.body key = Body key base filter)
    (hSeed : ExprAt nm names arena seedExpr base) (hGuard : ExprAt nm names arena guardExpr filter)
    (hr : Room arena (prepareBudget arena P (.call key) + 1)) :
    (do
      let a1 ← store.Store.clear arena .A
      let (bs, a2, vertices, seeds) ←
        finite_plan.read_facts a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
      if bs then
        let (bg, a3, vertices', guards) ←
          finite_plan.read_facts a2 vertices (Vec.new Fact) guardExpr
        if bg then
          let outcome ← guarded_closure.Table.start vertices'.len seeds.deref guards.deref capacity
          match outcome with
          | .Ready table => ok (guarded_source.Prepare.Ready ⟨table, vertices', a3⟩)
          | .InvalidVertex => ok (guarded_source.Prepare.Unsupported a3)
          | .CapacityLimit => ok (guarded_source.Prepare.CapacityLimit a3)
        else ok (guarded_source.Prepare.Unsupported a3)
      else ok (guarded_source.Prepare.Unsupported a2)) ⦃
    PreparedAt nm P (.call key) arena capacity ⦄ := by
  have hBudget : prepareBudget arena P (.call key) =
      1 + readFactsBudget arena.nodes.val.length base + readFactsBudget arena.nodes.val.length filter := by
    simp [prepareBudget, hBody, Body]
  rw [hBudget] at hr
  step with clear_spec arena .A hi (hr.mono (by omega)) as ⟨a1, hn1, ht1, hi1, hClear, _⟩
  have hSeedRoom : Room a1 (readFactsBudget a1.nodes.val.length base) := by
    rw [hn1]
    unfold Room at hr ⊢
    omega
  step with FinitePlan.read_facts_spec a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
    hNm hi1 (hSeed.extends (Extends.of_eq hn1)) (groundMemo_empty hClear)
    VerticesAt.empty FactsAt.nil hSeedRoom (room_slots a1 base hSeedRoom)
    as ⟨bs, a2, vertices, seeds, terms, ps, hReadSeed⟩
  have hn2 := hReadSeed.nodes.trans hn1
  have ht2 := hReadSeed.cost
  rw [hn1] at ht2
  cases bs with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hReadSeed.inv, hn2, by rw [hBudget]; omega⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hSeedShape := hReadSeed.shape rfl
    have hGuardRoom : Room a2 (readFactsBudget a2.nodes.val.length filter) := by
      rw [hn2]
      unfold Room at hr ⊢
      omega
    step with FinitePlan.read_facts_spec a2 vertices (Vec.new Fact) guardExpr
      hNm hReadSeed.inv (hGuard.extends (Extends.of_eq hn2)) hReadSeed.memo
      hReadSeed.vertices FactsAt.nil hGuardRoom (room_slots a2 filter hGuardRoom)
      as ⟨bg, a3, vertices', guards, terms', pg, hReadGuard⟩
    have hn3 := hReadGuard.nodes.trans hn2
    have ht3 := hReadGuard.cost
    rw [hn2] at ht3
    have hCost : a3.ticks.val ≤ arena.ticks.val + prepareBudget arena P (.call key) := by
      rw [hBudget]
      omega
    cases bg with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hReadGuard.inv, hn3, hCost⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      have hGuardShape := hReadGuard.shape rfl
      obtain ⟨more, hTerms⟩ := hReadGuard.vertex_ext
      have hSeeds : FactsAt terms' seeds.val ps := by
        rw [hTerms]
        exact FactsAt.grow (by simpa only [List.nil_append] using hReadSeed.factsAt) more
      have hGuards : FactsAt terms' guards.val pg := by
        simpa only [List.nil_append] using hReadGuard.factsAt
      step with GuardedClosure.start_spec vertices'.len seeds.deref guards.deref capacity as ⟨result, hs⟩
      cases result with
      | InvalidVertex =>
        exact (hs.2 ⟨by simpa [Vec.deref, Vec.len] using within_facts hReadGuard.vertices hSeeds,
          by simpa [Vec.deref, Vec.len] using within_facts hReadGuard.vertices hGuards⟩).elim
      | CapacityLimit =>
        apply (WP.spec_ok _).2
        exact ⟨hReadGuard.inv, hn3, hCost, vertices'.len.val, hs⟩
      | Ready table =>
        obtain ⟨_, hTable, hp, hk⟩ := hs
        let description : Description := ⟨terms', seeds.val, guards.val, ps, pg⟩
        apply (WP.spec_ok _).2
        refine ⟨⟨description, hReadGuard.inv, hReadGuard.vertices, hSeeds, hGuards, ?_, ?_⟩,
          hn3, hCost, ?_, hp, hk⟩
        · exact ⟨key, base, filter, rfl, hBody, hSeedShape, hGuardShape⟩
        · simpa [description, Vec.deref, Vec.len] using hTable
        · exact show Room a3 1 from by
            unfold Room at hr ⊢
            omega

/-- The actual source request either retains a certified guarded closure
cursor or returns the same arena nodes with a distinct refusal. -/
theorem prepare_spec {nm : Option Nat → Sym} {names : Nat → Name}
    (hNm : Function.Injective nm) (arena : store.Store) (defs : Slice eval.Expr)
    (P : Program) (q : Rel) (query : eval.Expr) (capacity : Usize)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P)
    (hq : ExprAt nm names arena query q) (hr : Room arena (prepareBudget arena P q + 1)) :
    guarded_source.prepare arena defs query capacity ⦃ PreparedAt nm P q arena capacity ⦄ := by
  have unsupported : PreparedAt nm P q arena capacity (.Unsupported arena) :=
    ⟨hi, rfl, Nat.le_add_right ..⟩
  unfold guarded_source.prepare
  cases hq <;> try exact (WP.spec_ok _).2 unsupported
  rename_i root
  dsimp only
  split
  · exact (WP.spec_ok _).2 unsupported
  · have hIndex : root.val < defs.val.length := by scalar_tac
    step with Slice.index_usize_spec defs root hIndex as ⟨raw, hRaw⟩
    have hAt := hP root.val
    rw [List.getElem?_eq_getElem hIndex, ← hRaw] at hAt
    generalize hBody : P.body (names root.val) = body at hAt
    cases hAt <;> try exact (WP.spec_ok _).2 unsupported
    case or hSeed hStep =>
      cases hStep <;> try exact (WP.spec_ok _).2 unsupported
      case and hComposition hGuard =>
        cases hComposition <;> try exact (WP.spec_ok _).2 unsupported
        case seq hLeft hRight =>
          cases hLeft <;> try exact (WP.spec_ok _).2 unsupported
          case call left =>
            cases hRight <;> try exact (WP.spec_ok _).2 unsupported
            case call right =>
              dsimp only
              split
              · exact (WP.spec_ok _).2 unsupported
              · rename_i hLeft
                simp at hLeft
                split
                · exact (WP.spec_ok _).2 unsupported
                · rename_i hRight
                  simp at hRight
                  rw [hLeft, hRight] at hBody
                  exact read_plan_spec hNm arena P (names root.val) _ _ _ _ capacity hi hBody hSeed hGuard hr

end RwLogVerified.GuardedSource
