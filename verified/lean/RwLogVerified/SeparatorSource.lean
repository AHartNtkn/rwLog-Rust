import RwLogVerified.FinitePlan
import RwLogVerified.SeparatorPath
import RwLog.Optimized.FiniteJoinPlan

/-!
# Source compilation for native separator paths

A chain of compositions is read into one checked ground carrier. Its
factors stay in source order while the native path compiles the suffixes.
The rendered relation eliminates every private intermediate coordinate.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SeparatorSource

open RwLogVerified.FiniteClosure (Fact Within RowsAt decodeFact bit fits_capacity_spec)
open RwLogVerified.FinitePlan (VerticesAt FactsAt GroundMemo ReadFactsPost read_facts_spec
  readFactsBudget readFactsSlots readFactsSlots_le_budget decode decode_injective facts_decode
  make_answers_pairs)
open RwLog.Optimized.FiniteJoinPlan (chain)

variable {nm : Option Nat → Sym} {names : Nat → Name}

abbrev NativeParts := Vec (Vec Fact)

def readBudget (nodes : Nat) : Rel → Nat
  | .seq first rest => readBudget nodes first + readBudget nodes rest
  | relation => readFactsBudget nodes relation

def budget (arena : store.Store) (query : Rel) : Nat := 1 + readBudget arena.nodes.val.length query + 1

private theorem chain_nil (left : PRel) : left.comp (chain []) = left := by
  ext ⟨x, z⟩
  change (∃ y, (x, y) ∈ left ∧ y = z) ↔ (x, z) ∈ left
  exact ⟨fun ⟨_, h, rfl⟩ => h, fun h => ⟨z, h, rfl⟩⟩

private theorem chain_one (relation : PRel) : chain [relation] = relation := chain_nil relation

private theorem chain_append (left right : List PRel) : chain (left ++ right) = (chain left).comp (chain right) := by
  induction left with
  | nil =>
    ext ⟨x, z⟩
    change (x, z) ∈ chain right ↔ ∃ y, x = y ∧ (y, z) ∈ chain right
    exact ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons first rest ih =>
    rw [List.cons_append, chain, ih, chain]
    ext ⟨x, z⟩
    change (∃ y, (x, y) ∈ first ∧ ∃ middle, (y, middle) ∈ chain rest ∧ (middle, z) ∈ chain right) ↔
      ∃ middle, (∃ y, (x, y) ∈ first ∧ (y, middle) ∈ chain rest) ∧ (middle, z) ∈ chain right
    exact ⟨fun ⟨y, ha, middle, hb, hc⟩ => ⟨middle, ⟨y, ha, hb⟩, hc⟩,
      fun ⟨middle, ⟨y, ha, hb⟩, hc⟩ => ⟨y, ha, middle, hb, hc⟩⟩

/-- The concrete rows denote the complete factor relation after decoding
against the same vertex table used by all other factors in the path. -/
def FactorAt (terms : List GTerm) (facts : Vec Fact) (meaning : PRel) : Prop :=
  ∃ pairs, FactsAt terms facts.val pairs ∧ meaning = {pair | pair ∈ pairs}

theorem FactorAt.grow {terms : List GTerm} {facts : Vec Fact} {meaning : PRel}
    (h : FactorAt terms facts meaning) (more : List GTerm) : FactorAt (terms ++ more) facts meaning := by
  obtain ⟨pairs, hf, hm⟩ := h
  exact ⟨pairs, hf.grow more, hm⟩

private theorem factors_grow {terms : List GTerm} {facts : List (Vec Fact)} {meaning : List PRel}
    (h : List.Forall₂ (FactorAt terms) facts meaning) (more : List GTerm) :
    List.Forall₂ (FactorAt (terms ++ more)) facts meaning := by
  induction h with
  | nil => exact .nil
  | cons first _ ih => exact .cons (first.grow more) ih

private theorem facts_within {terms : List GTerm} {facts : List Fact} {pairs : List (GTerm × GTerm)}
    (h : FactsAt terms facts pairs) : ∀ fact ∈ facts, Within terms.length fact := by
  induction h with
  | nil => simp
  | @cons fact _ _ _ hf _ ih =>
    intro other hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨(List.getElem?_eq_some_iff.mp hf.1).1, (List.getElem?_eq_some_iff.mp hf.2).1⟩
    · exact ih _ hm

private theorem read_side (arena : store.Store) (vertices : Vec store.TermId) (source : eval.Expr)
    {q : Rel} {terms : List GTerm} (hnm : Function.Injective nm) (hi : Inv arena)
    (he : ExprAt nm names arena source q) (hm : GroundMemo nm arena)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hr : Room arena (readFactsBudget arena.nodes.val.length q)) :
    finite_plan.read_facts arena vertices (Vec.new Fact) source ⦃ accepted out vs facts =>
      ∃ next pairs, ReadFactsPost nm arena out vertices.val vs.val [] facts.val terms next [] pairs q accepted ⦄ := by
  have hslots : (Vec.new Fact).val.length + readFactsSlots q ≤ Usize.max := by
    have hle := readFactsSlots_le_budget arena.nodes.val.length q
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    unfold Room at hr
    omega
  exact read_facts_spec arena vertices (Vec.new Fact) source hnm hi he hm hv FactsAt.nil hr hslots

structure ReadAt (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (arena out : store.Store) (oldParts parts : NativeParts) (vertices : Vec store.TermId)
    (terms nextTerms : List GTerm) (capacity allowance : Nat) (status : separator_source.Read) : Prop where
  inv : Inv out
  nodes : out.nodes.val = arena.nodes.val
  memo : GroundMemo nm out
  vertices : VerticesAt nm out.nodes.val vertices.val nextTerms
  termPrefix : terms <+: nextTerms
  ticks : out.ticks.val ≤ arena.ticks.val + allowance
  capacity : parts.val.length ≤ capacity
  relation : match status with
    | .Ready => ∃ added meanings, parts.val = oldParts.val ++ added ∧
        List.Forall₂ (FactorAt nextTerms) added meanings ∧ meanings ≠ [] ∧ P.pairs q = chain meanings
    | .Unsupported | .CapacityLimit => True

private theorem read_leaf_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (source : eval.Expr) (vertices : Vec store.TermId) (parts : NativeParts)
    (limits : separator_source.Limits) (terms : List GTerm) (hi : Inv arena)
    (hq : ExprAt nm names arena source q) (hm : GroundMemo nm arena)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hcap : parts.val.length ≤ limits.factors.val)
    (hr : Room arena (readFactsBudget arena.nodes.val.length q)) :
    separator_source.read_leaf arena vertices parts source limits ⦃ status out handles nextParts =>
      ∃ next, ReadAt nm P q arena out parts nextParts handles terms next limits.factors.val
        (readFactsBudget arena.nodes.val.length q) status ⦄ := by
  unfold separator_source.read_leaf
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨terms, hi, rfl, hm, hv, ⟨[], by simp⟩, by omega, hcap, trivial⟩
  · have hspace : parts.val.length < limits.factors.val := by scalar_tac
    step with read_side arena vertices source hnm hi hq hm hv hr
      as ⟨accepted, out, handles, facts, next, pairs, hread⟩
    obtain ⟨more, hmore⟩ := hread.vertex_ext
    cases accepted with
    | false =>
      exact (WP.spec_ok _).mpr ⟨next, hread.inv, hread.nodes, hread.memo, hread.vertices,
        ⟨more, hmore.symm⟩, hread.cost, hcap, trivial⟩
    | true =>
      simp only [ite_true]
      split
      · exact (WP.spec_ok _).mpr ⟨next, hread.inv, hread.nodes, hread.memo, hread.vertices,
          ⟨more, hmore.symm⟩, hread.cost, hcap, trivial⟩
      · step with Vec.push_spec parts facts (by scalar_tac) as ⟨collected, hcol⟩
        have hbound : collected.val.length ≤ limits.factors.val := by
          simp only [hcol, List.length_append, List.length_singleton]
          omega
        have hfactor : FactorAt next facts (P.pairs q) :=
          ⟨pairs, by simpa only [List.nil_append] using hread.factsAt, (hread.supported rfl).2 P⟩
        refine ⟨next, hread.inv, hread.nodes, hread.memo, hread.vertices, ⟨more, hmore.symm⟩,
          hread.cost, hbound, ?_⟩
        exact ⟨[facts], [P.pairs q], hcol, .cons hfactor .nil, by simp, (chain_one _).symm⟩

/-- A structural walk flattens either association of sequential
composition and grows one common ground carrier. -/
theorem read_chain_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (source : eval.Expr) (vertices : Vec store.TermId) (parts : NativeParts)
    (limits : separator_source.Limits) (terms : List GTerm) (hi : Inv arena)
    (hq : ExprAt nm names arena source q) (hm : GroundMemo nm arena)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hcap : parts.val.length ≤ limits.factors.val)
    (hr : Room arena (readBudget arena.nodes.val.length q)) :
    separator_source.read_chain arena vertices parts source limits ⦃ status out handles nextParts =>
      ∃ next, ReadAt nm P q arena out parts nextParts handles terms next limits.factors.val
        (readBudget arena.nodes.val.length q) status ⦄ := by
  induction source generalizing q arena terms vertices parts with
  | Zero | Span | Or | And | Conv | Call =>
    rw [separator_source.read_chain]
    cases hq; exact read_leaf_spec (names := names) hnm arena P _ _ vertices parts limits terms hi
      (by constructor <;> assumption) hm hv hcap hr
  | Seq left right ihA ihB =>
    cases hq
    rename_i a b ha hb
    rw [separator_source.read_chain]
    simp only [readBudget] at hr ⊢
    step with ihA (q := a) (arena := arena) (vertices := vertices) (parts := parts) (terms := terms)
      hi ha hm hv hcap (hr.mono (Nat.le_add_right _ _))
      as ⟨statusA, middle, handlesA, partsA, termsA, hA⟩
    cases statusA with
    | Unsupported | CapacityLimit =>
      refine (WP.spec_ok _).mpr ⟨termsA, hA.inv, hA.nodes, hA.memo, hA.vertices,
        hA.termPrefix, ?_, hA.capacity, trivial⟩
      have := hA.ticks
      omega
    | Ready =>
      have hb' := hb.extends (Extends.of_eq hA.nodes)
      have hroom : Room middle (readBudget middle.nodes.val.length b) := by
        rw [hA.nodes]
        have hspent := hA.ticks
        unfold Room at hr ⊢
        omega
      step with ihB (q := b) (arena := middle) (vertices := handlesA) (parts := partsA) (terms := termsA)
        hA.inv hb' hA.memo hA.vertices hA.capacity hroom
        as ⟨statusB, out, handlesB, partsB, termsB, hB⟩
      have hnodes := hB.nodes.trans hA.nodes
      have ht := hB.ticks
      rw [hA.nodes] at ht
      have hticks : out.ticks.val ≤ arena.ticks.val +
          (readBudget arena.nodes.val.length a + readBudget arena.nodes.val.length b) := by
        have htA := hA.ticks
        omega
      refine ⟨termsB, hB.inv, hnodes, hB.memo, hB.vertices, hA.termPrefix.trans hB.termPrefix,
        hticks, hB.capacity, ?_⟩
      cases statusB with
      | Unsupported | CapacityLimit => trivial
      | Ready =>
        obtain ⟨leftParts, leftMeanings, heLeft, hfLeft, hpLeft, hdLeft⟩ := hA.relation
        obtain ⟨rightParts, rightMeanings, heRight, hfRight, _, hdRight⟩ := hB.relation
        obtain ⟨more, hmore⟩ := hB.termPrefix
        have hfLeft' : List.Forall₂ (FactorAt termsB) leftParts leftMeanings :=
          hmore ▸ factors_grow hfLeft more
        refine ⟨leftParts ++ rightParts, leftMeanings ++ rightMeanings, ?_, List.rel_append hfLeft' hfRight,
          ?_, ?_⟩
        · rw [heRight, heLeft, List.append_assoc]
        · simp [hpLeft]
        · change (P.pairs a).comp (P.pairs b) = _
          rw [hdLeft, hdRight, chain_append]

open RwLogVerified.SeparatorPath (StageAt PathAt TickAt Reach ReachIf remainingTicks cacheCells)

private theorem usize_bound (value : Usize) : value.val ≤ Usize.max := by scalar_tac

private theorem all_allowed_loop_spec (width : Usize) (mask : Vec Bool)
    (hlen : mask.val.length ≤ width.val) (hmask : mask.val = List.replicate mask.val.length true) :
    separator_source.all_allowed_loop width mask ⦃ out => out.val = List.replicate width.val true ⦄ := by
  unfold separator_source.all_allowed_loop
  apply loop.spec_decr_nat (fun (state : Vec Bool) => width.val - state.val.length)
    (fun state => state.val.length ≤ width.val ∧ state.val = List.replicate state.val.length true)
  · intro state ⟨hbound, hexact⟩
    unfold separator_source.all_allowed_loop.body
    dsimp only
    split
    · rename_i hlt
      change state.len.val < width.val at hlt
      have hi : state.val.length < width.val := by simpa only [Vec.len_val] using hlt
      step with Vec.push_spec state true (hi.trans_le (usize_bound width)) as ⟨next, hn⟩
      have hlen : next.val.length = state.val.length + 1 := by simp only [hn, List.length_append, List.length_singleton]
      refine ⟨by omega, ?_, by omega⟩
      rw [hlen, hn]
      conv_lhs => rw [hexact]
      rw [← List.replicate_one, ← List.replicate_add]
    · rename_i hlt
      change ¬state.len.val < width.val at hlt
      rw [Vec.len_val] at hlt
      change ¬state.val.length < width.val at hlt
      have he : state.val.length = width.val := by omega
      exact (WP.spec_ok _).mpr (he ▸ hexact)
  · exact ⟨hlen, hmask⟩

theorem all_allowed_spec (width : Usize) :
    separator_source.all_allowed width ⦃ out => out.val = List.replicate width.val true ⦄ :=
  all_allowed_loop_spec width (Vec.new Bool) (by simp) (by simp)

structure StageMatches (width : Nat) (stage : separator_path.Stage) (facts : Vec Fact) : Prop where
  valid : StageAt width stage
  unrestricted : stage.allow.val = List.replicate width true
  rows : RowsAt width facts.val stage.rows.val

theorem compile_loop_spec (parts : Slice (Vec Fact)) (width capacity : Usize)
    (stages : Vec separator_path.Stage) (cursor : Usize) (hbound : cursor.val ≤ parts.val.length)
    (hprefix : List.Forall₂ (StageMatches width.val) stages.val (parts.val.take cursor.val)) :
    separator_source.compile_loop parts width capacity stages cursor ⦃ result =>
      match result with
      | none => True
      | some out => List.Forall₂ (StageMatches width.val) out.val parts.val ⦄ := by
  unfold separator_source.compile_loop
  apply loop.spec_decr_nat (fun state : Vec separator_path.Stage × Usize => parts.val.length - state.2.val)
    (fun state => state.2.val ≤ parts.val.length ∧
      List.Forall₂ (StageMatches width.val) state.1.val (parts.val.take state.2.val))
  · rintro ⟨stages, cursor⟩ ⟨hle, hparts⟩
    unfold separator_source.compile_loop.body
    dsimp only
    split
    · have hi : cursor.val < parts.val.length := by scalar_tac
      step with Slice.index_usize_spec parts cursor hi as ⟨facts, hf⟩
      step with all_allowed_spec width as ⟨allow, ha⟩
      step with SeparatorPath.stage_check_spec width facts.deref allow capacity as ⟨checked, hcheck⟩
      cases checked with
      | Invalid | CapacityLimit => exact (WP.spec_ok _).mpr trivial
      | Ready stage =>
        obtain ⟨hs, hallow, hrows⟩ := hcheck
        have hmatch : StageMatches width.val stage facts :=
          ⟨hs, by rw [hallow, ha], by simpa only [Vec.deref, Slice.from_val] using hrows⟩
        have hstages : stages.val.length = cursor.val := by
          have hp := hparts.length_eq
          change stages.val.length = (parts.val.take cursor.val).length at hp
          simpa only [List.length_take, Nat.min_eq_left (show cursor.val ≤ parts.val.length from hle)] using hp
        have hspace : stages.val.length < Usize.max := hstages ▸ hi.trans_le parts.length_ineq
        step with Vec.push_spec stages stage hspace as ⟨nextStages, hnextStages⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = cursor.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hnextStages, hn, List.take_succ_eq_append_getElem hi, ← hf]
        exact List.rel_append hparts (.cons hmatch .nil)
    · have he : cursor.val = parts.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he, List.take_length] using hparts)
  · exact ⟨hbound, hprefix⟩

theorem compile_spec (parts : Slice (Vec Fact)) (width capacity : Usize) :
    separator_source.compile parts width capacity ⦃ result =>
      match result with
      | none => True
      | some out => List.Forall₂ (StageMatches width.val) out.val parts.val ⦄ :=
  compile_loop_spec parts width capacity (Vec.new separator_path.Stage) 0#usize (by simp) (by simp)

/-- Native execution reaches the publication of every layer. Each loop
iteration that continues spends one of the path cursor's remaining ticks. -/
theorem complete_spec (path : separator_path.Path) (h : PathAt path) :
    separator_source.complete path ⦃ out => PathAt out ∧ out.stages = path.stages ∧
      out.finish = path.finish ∧ out.completed.val.length = out.stages.val.length + 1 ⦄ := by
  unfold separator_source.complete separator_source.complete_loop
  apply loop.spec_decr_nat remainingTicks
    (fun current => PathAt current ∧ current.stages = path.stages ∧ current.finish = path.finish)
  · intro current ⟨hcurrent, hs, hf⟩
    unfold separator_source.complete_loop.body
    step with SeparatorPath.tick_spec current hcurrent as ⟨event, next, ht⟩
    have progress := SeparatorPath.tick_progress hcurrent ht
    obtain ⟨hn, hstage, hfinish, _, eventPost⟩ := ht
    cases event with
    | Row _ _ _ _ _ | Published _ =>
      change remainingTicks next + 1 = remainingTicks current at progress
      exact (WP.spec_ok _).mpr ⟨hn, hstage.trans hs, hfinish.trans hf, by omega⟩
    | Complete =>
      obtain ⟨rfl, hl⟩ := eventPost
      exact (WP.spec_ok _).mpr ⟨hn, hs, hf, hl⟩
  · exact ⟨h, rfl, rfl⟩

private theorem append_facts_loop_spec (before : List Fact) (out : Vec Fact) (row : Slice Fact)
    (cursor : Usize) (hcap : before.length + row.val.length ≤ Usize.max)
    (hcursor : cursor.val ≤ row.val.length) (hprefix : out.val = before ++ row.val.take cursor.val) :
    separator_source.append_facts_loop out row cursor ⦃ result => result.val = before ++ row.val ⦄ := by
  unfold separator_source.append_facts_loop
  apply loop.spec_decr_nat (fun state : Vec Fact × Usize => row.val.length - state.2.val)
    (fun state => state.2.val ≤ row.val.length ∧ state.1.val = before ++ row.val.take state.2.val)
  · rintro ⟨facts, cursor⟩ ⟨hle, hpartial⟩
    change facts.val = before ++ row.val.take cursor.val at hpartial
    unfold separator_source.append_facts_loop.body
    dsimp only
    split
    · have hi : cursor.val < row.val.length := by scalar_tac
      have hs : facts.val.length < Usize.max := by
        rw [hpartial, List.length_append, List.length_take, Nat.min_eq_left hi.le]
        omega
      step with Slice.index_usize_spec row cursor hi as ⟨fact, hfact⟩
      step with Vec.push_spec facts fact hs as ⟨more, hmore⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hnext : next.val = cursor.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hmore, hpartial, hnext, List.take_succ_eq_append_getElem hi, hfact, List.append_assoc]
    · have he : cursor.val = row.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he, List.take_length] using hpartial)
  · exact ⟨hcursor, hprefix⟩

theorem append_facts_spec (out : Vec Fact) (row : Slice Fact)
    (hcap : out.val.length + row.val.length ≤ Usize.max) :
    separator_source.append_facts out row ⦃ result => result.val = out.val ++ row.val ⦄ :=
  append_facts_loop_spec out.val out row 0#usize hcap (by simp) (by simp)

def Endpoint (path : separator_path.Path) (fact : Fact) : Prop :=
  Within path.finish.val.length fact ∧
    Reach path.finish.val path.stages.val fact.1.val fact.2.val

private def CollectedAt (path : separator_path.Path) (cursor : Nat) (facts : List Fact) : Prop :=
  cursor ≤ path.finish.val.length ∧ facts.length ≤ cursor * path.finish.val.length ∧
    ∀ fact : Fact, fact ∈ facts ↔ fact.1.val < cursor ∧ fact.2.val < path.finish.val.length ∧
      Reach path.finish.val path.stages.val fact.1.val fact.2.val

private theorem collect_loop_spec (path : separator_path.Path) (width : Usize)
    (out : Vec Fact) (cursor : Usize) (h : PathAt path)
    (hdone : path.stages.val.length < path.completed.val.length)
    (hw : width.val = path.finish.val.length) (harea : width.val * width.val ≤ Usize.max)
    (hinit : CollectedAt path cursor.val out.val) :
    separator_source.collect_loop path width out cursor ⦃ result =>
      match result with
      | none => False
      | some facts => ∀ fact, fact ∈ facts.val ↔ Endpoint path fact ⦄ := by
  unfold separator_source.collect_loop
  apply loop.spec_decr_nat (fun state : Vec Fact × Usize => width.val - state.2.val)
    (fun state => CollectedAt path state.2.val state.1.val)
  · rintro ⟨out, cursor⟩ ⟨hc, hsize, hmem⟩
    change cursor.val ≤ path.finish.val.length at hc
    change out.val.length ≤ cursor.val * path.finish.val.length at hsize
    change ∀ fact : Fact, fact ∈ out.val ↔ fact.1.val < cursor.val ∧ fact.2.val < path.finish.val.length ∧
      Reach path.finish.val path.stages.val fact.1.val fact.2.val at hmem
    unfold separator_source.collect_loop.body
    dsimp only
    split
    · have hi : cursor.val < width.val := by scalar_tac
      have hi' : cursor.val < path.finish.val.length := hw ▸ hi
      step with SeparatorPath.project_spec path cursor h as ⟨projected, hp⟩
      cases projected with
      | Invalid => exact (Nat.not_lt_of_ge hp hi').elim
      | Pending => exact (Nat.not_lt_of_ge hp.2 hdone).elim
      | Complete row =>
        obtain ⟨_, _, hrsize, hr⟩ := hp
        have hrowlen : row.deref.val.length = row.val.length := by simp only [Vec.deref, Slice.from_val]
        have hadd : cursor.val * width.val + width.val = (cursor.val + 1) * width.val := by
          rw [Nat.add_mul, Nat.one_mul]
        have hcombined : out.val.length + row.deref.val.length ≤ (cursor.val + 1) * width.val := by
          rw [hrowlen, ← hadd]
          exact Nat.add_le_add (hw.symm ▸ hsize) (hw.symm ▸ hrsize)
        have hcap : out.val.length + row.deref.val.length ≤ Usize.max :=
          (hcombined.trans (Nat.mul_le_mul_right width.val hi)).trans harea
        step with append_facts_spec out row.deref hcap as ⟨appended, happended⟩
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val = cursor.val + 1 := by scalar_tac
        have hresult : appended.val.length ≤ next.val * path.finish.val.length := by
          rw [happended, List.length_append, hnext, ← hw]
          exact hcombined
        refine ⟨⟨by omega, hresult, ?_⟩, by omega⟩
        intro fact
        rw [happended, List.mem_append, hmem fact, hnext]
        have hr' : fact ∈ row.deref.val ↔ fact.1 = cursor ∧ fact.2.val < path.finish.val.length ∧
            Reach path.finish.val path.stages.val cursor.val fact.2.val := by
          simpa only [Vec.deref, Slice.from_val] using hr fact
        rw [hr']
        constructor
        · rintro (⟨hx, hz, hreach⟩ | ⟨hsame, hz, hreach⟩)
          · exact ⟨by omega, hz, hreach⟩
          · rw [hsame]
            exact ⟨Nat.lt_succ_self _, hz, hreach⟩
        · rintro ⟨hx, hz, hreach⟩
          by_cases hbefore : fact.1.val < cursor.val
          · exact Or.inl ⟨hbefore, hz, hreach⟩
          · have he : fact.1.val = cursor.val := by omega
            have hs : fact.1 = cursor := by scalar_tac
            exact Or.inr ⟨hs, hz, he ▸ hreach⟩
    · have he : cursor.val = path.finish.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (fun fact => by simpa only [he, Endpoint, Within, and_assoc] using hmem fact)
  · exact hinit

/-- The root readout enumerates every source once and reports all endpoints
from its completed row. No unpublished layer is interpreted as empty. -/
theorem collect_spec (path : separator_path.Path) (width : Usize) (h : PathAt path)
    (hdone : path.stages.val.length < path.completed.val.length)
    (hw : width.val = path.finish.val.length) (harea : width.val * width.val ≤ Usize.max) :
    separator_source.collect path width ⦃ result =>
      match result with
      | none => False
      | some facts => ∀ fact, fact ∈ facts.val ↔ Endpoint path fact ⦄ :=
  collect_loop_spec path width (Vec.new Fact) 0#usize h hdone hw harea ⟨by simp, by simp, by simp⟩

private theorem FactorAt.mem {terms : List GTerm} {facts : Vec Fact} {meaning : PRel}
    (h : FactorAt terms facts meaning) (pair : GTerm × GTerm) :
    pair ∈ meaning ↔ ∃ raw ∈ facts.val, decodeFact (decode terms) raw = pair := by
  obtain ⟨pairs, hf, hm⟩ := h
  rw [hm, ← facts_decode hf]
  exact List.mem_map

private theorem FactorAt.within {terms : List GTerm} {facts : Vec Fact} {meaning : PRel}
    (h : FactorAt terms facts meaning) (pair : Fact) (hm : pair ∈ facts.val) : Within terms.length pair := by
  obtain ⟨_, hf, _⟩ := h
  exact facts_within hf pair hm

private theorem compiled_shapes {width : Nat} {stages : List separator_path.Stage} {parts : List (Vec Fact)}
    (h : List.Forall₂ (StageMatches width) stages parts) :
    ∀ stage ∈ stages, StageAt stage.allow.val.length stage := by
  induction h with
  | nil => simp
  | cons hstage _ ih =>
    intro stage hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hstage.valid.allowSize.symm ▸ hstage.valid
    · exact ih stage hm

private def StageMeaning (width : Nat) (terms : List GTerm) (stage : separator_path.Stage) (meaning : PRel) : Prop :=
  ∃ facts, StageMatches width stage facts ∧ FactorAt terms facts meaning

private theorem compiled_meaning {width : Nat} {terms : List GTerm}
    {stages : List separator_path.Stage} {parts : List (Vec Fact)} {meanings : List PRel}
    (hcompiled : List.Forall₂ (StageMatches width) stages parts)
    (hdecoded : List.Forall₂ (FactorAt terms) parts meanings) :
    List.Forall₂ (StageMeaning width terms) stages meanings := by
  induction hcompiled generalizing meanings with
  | nil => cases hdecoded; exact .nil
  | cons hstage _ ih =>
    cases hdecoded with
    | cons hfactor hrest => exact .cons ⟨_, hstage, hfactor⟩ (ih hrest)

private theorem all_bit (width position : Nat) (hp : position < width) :
    bit (List.replicate width true) position = true := by
  have hi : position < (List.replicate width true).length := by simpa using hp
  simp only [bit, List.getElem?_eq_getElem hi, List.getElem_replicate, Option.getD_some]

/-- The native suffix recurrence has one existential intermediate per
composition, with all witnesses interpreted in the same ground carrier. -/
theorem reach_source {arena : store.Store} {handles : List store.TermId} {terms : List GTerm}
    {stages : List separator_path.Stage} {meanings : List PRel}
    (hv : VerticesAt nm arena.nodes.val handles terms)
    (h : List.Forall₂ (StageMeaning handles.length terms) stages meanings)
    (source endpoint : Usize) (hx : source.val < handles.length) (hz : endpoint.val < handles.length) :
    Reach (List.replicate handles.length true) stages source.val endpoint.val ↔
      (decode terms source, decode terms endpoint) ∈ chain meanings := by
  induction h generalizing source with
  | nil =>
    change (source.val = endpoint.val ∧ bit (List.replicate handles.length true) endpoint.val = true) ↔
      decode terms source = decode terms endpoint
    simp only [all_bit _ _ hz, eq_self, and_true]
    constructor
    · intro h
      have he : source = endpoint := by scalar_tac
      exact congrArg (decode terms) he
    · intro h
      exact congrArg UScalar.val (decode_injective hv source endpoint hx hz h)
  | @cons stage meaning stages meanings hStage _ ih =>
    obtain ⟨facts, hcompiled, hfactor⟩ := hStage
    change (SeparatorPath.enabled stage source.val = true ∧
        ∃ y ∈ SeparatorPath.nextVertices stage source.val,
          Reach (List.replicate handles.length true) stages y.val endpoint.val) ↔
      ∃ middle, (decode terms source, middle) ∈ meaning ∧ (middle, decode terms endpoint) ∈ chain meanings
    have ha : SeparatorPath.enabled stage source.val = true := by
      rw [SeparatorPath.enabled, hcompiled.unrestricted, all_bit _ _ hx]
    simp only [ha, eq_self, true_and]
    constructor
    · rintro ⟨y, hy, htail⟩
      have hwithin : y.val < handles.length := hcompiled.valid.live source y hy
      have hraw : (source, y) ∈ facts.val := (hcompiled.rows.lookup source y).mp hy
      exact ⟨decode terms y, (hfactor.mem _).mpr ⟨(source, y), hraw, rfl⟩, (ih y hwithin).mp htail⟩
    · rintro ⟨middle, hfirst, htail⟩
      obtain ⟨⟨x, y⟩, hraw, he⟩ := (hfactor.mem _).mp hfirst
      have hwithin : Within handles.length (x, y) := hv.length.symm ▸ hfactor.within (x, y) hraw
      change (decode terms x, decode terms y) = (decode terms source, middle) at he
      obtain ⟨heX, heY⟩ := Prod.mk.inj he
      have hx' := decode_injective hv x source hwithin.1 hx heX
      subst x
      exact ⟨y, (hcompiled.rows.lookup source y).mpr hraw, (ih y hwithin.2).mpr (heY.symm ▸ htail)⟩

private theorem covered_endpoints {terms : List GTerm} {parts : List (Vec Fact)} {meanings : List PRel}
    (h : List.Forall₂ (FactorAt terms) parts meanings) (hn : meanings ≠ []) (pair : GTerm × GTerm)
    (hm : pair ∈ chain meanings) : ∃ fact : Fact, Within terms.length fact ∧ decodeFact (decode terms) fact = pair := by
  induction h generalizing pair with
  | nil => contradiction
  | @cons facts meaning parts meanings hf _ ih =>
    obtain ⟨x, z⟩ := pair
    change ∃ mid, (x, mid) ∈ meaning ∧ (mid, z) ∈ chain meanings at hm
    obtain ⟨mid, hleft, hright⟩ := hm
    obtain ⟨⟨a, b⟩, hab, he⟩ := (hf.mem _).mp hleft
    have hw := hf.within (a, b) hab
    cases meanings with
    | nil =>
      change mid = z at hright
      exact ⟨(a, b), hw, hright ▸ he⟩
    | cons next rest =>
      obtain ⟨⟨c, d⟩, hd, he'⟩ := ih (List.cons_ne_nil _ _) (mid, z) hright
      change (decode terms a, decode terms b) = (x, mid) at he
      change (decode terms c, decode terms d) = (mid, z) at he'
      exact ⟨(a, d), ⟨hw.1, hd.2⟩, Prod.ext (Prod.mk.inj he).1 (Prod.mk.inj he').2⟩

/-- The projected endpoint list, read back through its original handles,
is exactly the composition of the recognized source factor relations. -/
theorem decoded_projection {arena : store.Store} {handles : List store.TermId}
    {terms : List GTerm} {parts : List (Vec Fact)} {meanings : List PRel}
    (hv : VerticesAt nm arena.nodes.val handles terms) (path : separator_path.Path) (facts : List Fact)
    (hcompile : List.Forall₂ (StageMatches handles.length) path.stages.val parts)
    (hdecoded : List.Forall₂ (FactorAt terms) parts meanings) (hn : meanings ≠ [])
    (hfinish : path.finish.val = List.replicate handles.length true)
    (hproject : ∀ fact, fact ∈ facts ↔ Endpoint path fact) :
    {pair | pair ∈ facts.map (decodeFact (decode terms))} = chain meanings := by
  have hw : path.finish.val.length = handles.length := by simp only [hfinish, List.length_replicate]
  have hmeaning := compiled_meaning hcompile hdecoded
  ext pair
  simp only [Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨⟨x, z⟩, hp, rfl⟩
    obtain ⟨⟨hx, hz⟩, hr⟩ := (hproject (x, z)).mp hp
    rw [hfinish] at hr
    exact (reach_source hv hmeaning x z (hw ▸ hx) (hw ▸ hz)).mp hr
  · intro hp
    obtain ⟨⟨x, z⟩, hwithin, he⟩ := covered_endpoints hdecoded hn pair hp
    have hx : x.val < handles.length := hv.length.symm ▸ hwithin.1
    have hz : z.val < handles.length := hv.length.symm ▸ hwithin.2
    have he' : (decode terms x, decode terms z) = pair := he
    have hr := (reach_source hv hmeaning x z hx hz).mpr (he'.symm ▸ hp)
    exact ⟨(x, z), (hproject _).mpr ⟨⟨hw.symm ▸ hx, hw.symm ▸ hz⟩, hfinish.symm ▸ hr⟩, he⟩

def SourcePost (nm : Option Nat → Sym) (arena out : store.Store) (P : Program) (q : Rel)
    (allowance : Nat) (result : finite_plan.PlanResult) : Prop :=
  Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + allowance ∧
    match result with
    | .Complete answers => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
    | .Unsupported | .CapacityLimit => out.nodes.val = arena.nodes.val

theorem solve_spec (arena : store.Store) (P : Program) (q : Rel)
    (vertices : Slice store.TermId) (parts : Slice (Vec Fact)) (limits : separator_source.Limits)
    (terms : List GTerm) (meanings : List PRel) (hi : Inv arena)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hsource : List.Forall₂ (FactorAt terms) parts.val meanings) (hn : meanings ≠ [])
    (hdenote : P.pairs q = chain meanings) (hr : Room arena 1) :
    separator_source.solve arena vertices parts limits ⦃ result out => SourcePost nm arena out P q 1 result ⦄ := by
  have capped : SourcePost nm arena arena P q 1 .CapacityLimit :=
    ⟨hi, Extends.refl _, by omega, rfl⟩
  unfold separator_source.solve
  dsimp only
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · exact (WP.spec_ok _).mpr capped
  step with compile_spec parts vertices.len limits.facts_per_factor as ⟨compiled, hcompiled⟩
  cases compiled with
  | none => exact (WP.spec_ok _).mpr capped
  | some stages =>
    have hs : List.Forall₂ (StageMatches vertices.len.val) stages.val parts.val := hcompiled
    step with all_allowed_spec vertices.len as ⟨finish, hfinish⟩
    step with SeparatorPath.start_spec stages finish limits.cells (compiled_shapes hs) as ⟨start, hstart⟩
    cases start with
    | Invalid | CapacityLimit => exact (WP.spec_ok _).mpr capped
    | Ready path =>
      obtain ⟨hpath, hstages, hmask, _, _, hc⟩ := hstart
      step with complete_spec path hpath as ⟨ready, hready, hstageReady, hmaskReady, hdone⟩
      have hwidth : vertices.len.val = vertices.val.length := by scalar_tac
      have hwidthFinish : vertices.len.val = finish.val.length := by
        rw [hfinish, List.length_replicate]
      have hwidthReady : vertices.len.val = ready.finish.val.length := by
        rw [hmaskReady, hmask]
        exact hwidthFinish
      have hsize : vertices.len.val * vertices.len.val ≤ limits.cells.val := by
        have hbase := Nat.mul_le_mul_right (vertices.len.val * vertices.len.val)
          (show 1 ≤ stages.val.length + 1 by omega)
        simp only [Nat.one_mul] at hbase
        apply hbase.trans
        simpa only [cacheCells, ← hwidthFinish] using hc
      have hmax := usize_bound limits.cells
      step with collect_spec ready vertices.len hready (by omega) hwidthReady (hsize.trans hmax)
        as ⟨collected, hcollected⟩
      cases collected with
      | none => exact hcollected.elim
      | some facts =>
        have hquery : List.Forall₂ (StageMatches vertices.val.length) ready.stages.val parts.val := by
          rw [hstageReady, hstages, ← hwidth]
          exact hs
        have hfinish' : ready.finish.val = List.replicate vertices.val.length true := by
          rw [hmaskReady, hmask, hfinish, hwidth]
        have hd := decoded_projection hv ready facts.val hquery hsource hn hfinish' hcollected
        step with alloc_spec arena .Nil hi trivial hr as ⟨nil, out, hout, hticks, _, more, hn, hnil⟩
        have hv' : VerticesAt nm out.nodes.val vertices.val terms := by
          rw [hn]
          exact hv.append_nodes more
        have hwithin (fact : Fact) (hm : fact ∈ facts.deref.val) : Within vertices.val.length fact := by
          have hmem : fact ∈ facts.val := by simpa only [Vec.deref, Slice.from_val] using hm
          have hfact : Within ready.finish.val.length fact := ((hcollected fact).mp hmem).1
          rw [hfinish', List.length_replicate] at hfact
          exact hfact
        step with make_answers_pairs out vertices facts.deref nil terms P.sorts.interp hv' hnil hwithin
          as ⟨answers, ha⟩
        refine ⟨hout, ⟨more, hn⟩, hticks.le, ha.trans ?_⟩
        simpa only [Vec.deref, Slice.from_val, hdenote] using hd

/-- The extracted source entry either reports the exact finite composition
at the program's fixed interpretation or returns its original arena handles
with an unsupported or capacity status. -/
theorem try_path_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (source : eval.Expr) (limits : separator_source.Limits) (hi : Inv arena)
    (hq : ExprAt nm names arena source q) (hr : Room arena (budget arena q)) :
    separator_source.try_path arena source limits ⦃ result out =>
      SourcePost nm arena out P q (budget arena q) result ⦄ := by
  have refused (r : Rel) :
      (ok (.Unsupported, arena) : Result (finite_plan.PlanResult × store.Store)) ⦃ result out =>
        SourcePost nm arena out P r (budget arena r) result ⦄ :=
    (WP.spec_ok _).mpr ⟨hi, Extends.refl _, Nat.le_add_right _ _, rfl⟩
  unfold separator_source.try_path
  cases hq <;> try (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact refused _)
  case seq ha hb =>
    rename_i left right a b
    simp only [bind_ok, ↓reduceIte]
    have capped : SourcePost nm arena arena P (.seq a b) (budget arena (.seq a b)) .CapacityLimit :=
      ⟨hi, Extends.refl _, Nat.le_add_right _ _, rfl⟩
    step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
    split
    · exact (WP.spec_ok _).mpr capped
    split
    · exact (WP.spec_ok _).mpr capped
    split
    · exact (WP.spec_ok _).mpr capped
    have hallow : Room arena 1 := hr.mono (by unfold budget; omega)
    step with clear_spec arena .A hi hallow as ⟨cleared, hnodes, hticks, hI, hclear, _⟩
    have hroomRead : Room cleared (readBudget cleared.nodes.val.length (.seq a b)) := by
      rw [hnodes]
      unfold budget at hr
      unfold Room at hr ⊢
      omega
    step with read_chain_spec hnm cleared P (.seq a b) (.Seq left right)
      (Vec.new store.TermId) (Vec.new (Vec Fact)) limits [] hI
      ((ExprAt.seq ha hb).extends (Extends.of_eq hnodes)) (FinitePlan.groundMemo_empty hclear)
      VerticesAt.empty (by simp) hroomRead
      as ⟨status, readArena, vertices, parts, terms, hread⟩
    have hn := hread.nodes.trans hnodes
    have hspent := hread.ticks
    rw [hnodes] at hspent
    cases status with
    | Unsupported | CapacityLimit =>
      refine (WP.spec_ok _).mpr ⟨hread.inv, Extends.of_eq hn, ?_, hn⟩
      unfold budget
      omega
    | Ready =>
      obtain ⟨added, meanings, hparts, hm, hnonempty, hsem⟩ := hread.relation
      have hsrc : List.Forall₂ (FactorAt terms) parts.deref.val meanings := by
        have he : parts.val = added := by simpa using hparts
        simpa only [Vec.deref, Slice.from_val, he] using hm
      have hV : VerticesAt nm readArena.nodes.val vertices.deref.val terms := by
        simpa only [Vec.deref, Slice.from_val] using hread.vertices
      have hr' : Room readArena 1 := by
        unfold budget at hr
        unfold Room at hr ⊢
        omega
      step with solve_spec readArena P (.seq a b) vertices.deref parts.deref limits terms meanings
        hread.inv hV hsrc hnonempty hsem hr' as ⟨result, out, hresult⟩
      have ht := hresult.2.2.1
      refine ⟨hresult.1, (Extends.of_eq hn).trans hresult.2.1, ?_, ?_⟩
      · unfold budget
        omega
      · cases result with
        | Complete answers => exact hresult.2.2.2
        | Unsupported | CapacityLimit => exact hresult.2.2.2.trans hn

end RwLogVerified.SeparatorSource
