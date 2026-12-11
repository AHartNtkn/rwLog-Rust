import RwLogVerified.FinitePlan
import RwLog.Optimized.ClosureLinearization

/-!
# Extracted nonlinear finite closure

Both operands use the same append-only table. Each ordered premise pair
belongs to the activation of the later operand, or to the self join when
its operands coincide.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core
open RwLogVerified.FiniteClosure

namespace RwLogVerified.NonlinearClosure

def Compose (left right result : Fact) : Prop :=
  left.2 = right.1 ∧ result = (left.1, right.2)

def Activated (earlier : List Fact) (pivot result : Fact) : Prop :=
  Compose pivot pivot result ∨
    ∃ other ∈ earlier, Compose other pivot result ∨ Compose pivot other result

/-- Insertion position owns each ordered premise pair independently of
whether its middle coordinates match. -/
def Candidate (later : Nat) (left right : Nat) : Prop :=
  (left < later ∧ right = later) ∨ (left = later ∧ right ≤ later)

theorem candidate_owner (left right owner : Nat) : Candidate owner left right ↔ owner = max left right := by
  unfold Candidate
  omega

theorem candidate_square (earlier : Nat) :
    (earlier + 1) * (earlier + 1) = earlier * earlier + (2 * earlier + 1) := by
  ring

private theorem compose_reach {seeds : List Fact} {left right result : Fact}
    (hl : Reach seeds seeds left) (hr : Reach seeds seeds right) (hc : Compose left right result) :
    Reach seeds seeds result := by
  obtain ⟨a, b⟩ := left
  obtain ⟨c, d⟩ := right
  change b = c ∧ result = (a, d) at hc
  obtain ⟨rfl, rfl⟩ := hc
  have appendPath {p : Fact} (path : Reach seeds seeds p) :
      ∀ a, Reach seeds seeds (a, p.1) → Reach seeds seeds (a, p.2) := by
    induction path with
    | @seed p hp =>
      obtain ⟨x, y⟩ := p
      exact fun a ha => .step ha hp
    | step _ he ih => exact fun a ha => .step (ih a ha) he
  exact appendPath hr a hl

private theorem attempt_spec (vertices : Usize) (left right : Fact) (seen : Slice Bool)
    (queue : Vec Fact) (hwork : WorklistAt vertices.val seen.val queue.val)
    (hl : Within vertices.val left) (hr : Within vertices.val right) :
    nonlinear_closure.attempt vertices left right seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧ Adds queue.val (Compose left right) out.2.val ⦄ := by
  obtain ⟨x, y⟩ := left
  obtain ⟨v, z⟩ := right
  change WP.spec (if y = v then finite_closure.publish vertices (x, z) seen queue
    else ok (seen, queue)) _
  split
  · rename_i he
    refine WP.spec_mono (publish_spec vertices (x, z) seen queue hwork ⟨hl.1, hr.2⟩) ?_
    rintro ⟨newSeen, newQueue⟩ ⟨hw, ha⟩
    exact ⟨hw, adds_equiv ha (fun p => by simp [Compose, he])⟩
  · rename_i he
    rw [WP.spec_ok]
    exact ⟨hwork, ⟨⟨[], by simp⟩, fun p => by simp [Compose, he]⟩⟩

private theorem Activated.snoc (earlier : List Fact) (pivot other result : Fact) :
    Activated (earlier ++ [other]) pivot result ↔
      Activated earlier pivot result ∨ Compose other pivot result ∨ Compose pivot other result := by
  simp only [Activated, List.mem_append, List.mem_singleton]
  constructor
  · rintro (hself | ⟨item, (hm | rfl), h⟩)
    · exact Or.inl (Or.inl hself)
    · exact Or.inl (Or.inr ⟨item, hm, h⟩)
    · exact Or.inr h
  · rintro ((hself | ⟨item, hm, h⟩) | hother)
    · exact Or.inl hself
    · exact Or.inr ⟨item, Or.inl hm, h⟩
    · exact Or.inr ⟨other, Or.inr rfl, hother⟩

private theorem prefix_take {initial out : List Fact} (h : initial <+: out)
    (n : Nat) (hn : n ≤ initial.length) : out.take n = initial.take n := by
  obtain ⟨suffix, h⟩ := h
  rw [← h, List.take_append_of_le_length hn]

private theorem activate_loop_spec (vertices : Usize) (pivot : Fact) (finish earlier : Usize)
    (initial : List Fact) (seen : Slice Bool) (queue : Vec Fact)
    (hpivot : Within vertices.val pivot) (hfinish : finish.val ≤ initial.length)
    (hindex : earlier.val ≤ finish.val)
    (hwork : WorklistAt vertices.val seen.val queue.val)
    (hadds : Adds initial (Activated (initial.take earlier.val) pivot) queue.val) :
    nonlinear_closure.activate_loop vertices pivot finish seen queue earlier ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
        Adds initial (Activated (initial.take finish.val) pivot) out.2.val ⦄ := by
  unfold nonlinear_closure.activate_loop
  apply loop.spec_decr_nat
    (fun state : Slice Bool × Vec Fact × Usize => finish.val - state.2.2.val)
    (fun state => state.2.2.val ≤ finish.val ∧
      WorklistAt vertices.val state.1.val state.2.1.val ∧
      Adds initial (Activated (initial.take state.2.2.val) pivot) state.2.1.val)
  · rintro ⟨seen, queue, cursor⟩ ⟨hi, hwork, ha⟩
    unfold nonlinear_closure.activate_loop.body
    dsimp only at hi hwork ha ⊢
    split
    · rename_i hlt
      have hcur : cursor.val < finish.val := by scalar_tac
      have hgrows := ha.order.length_le
      have hbound : cursor.val < queue.val.length := by omega
      step with Vec.index_usize_spec queue cursor hbound as ⟨other, hother⟩
      have hm : other ∈ queue.val := by simpa only [← hother] using List.getElem_mem hbound
      have hvalid := hwork.bounded _ hm
      step with attempt_spec vertices other pivot seen queue hwork hvalid hpivot
        as ⟨seen', queue', hw', ha'⟩
      step with attempt_spec vertices pivot other seen' queue' hw' hpivot hvalid
        as ⟨seen'', queue'', hw'', ha''⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      have htake : initial.take next.val = initial.take cursor.val ++ [other] := by
        calc
          initial.take next.val = queue.val.take (cursor.val + 1) := by
            rw [hn, prefix_take ha.order _ (by omega)]
          _ = queue.val.take cursor.val ++ [other] := by
            rw [List.take_succ_eq_append_getElem hbound, ← hother]
          _ = initial.take cursor.val ++ [other] := by
            rw [prefix_take ha.order _ (by omega)]
      refine ⟨by omega, hw'', adds_equiv (adds_merge (adds_merge ha ha') ha'') (fun p => ?_), by omega⟩
      rw [htake, Activated.snoc, or_assoc]
    · rename_i hge
      have he : cursor.val = finish.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hwork, by simpa only [he] using ha⟩
  · exact ⟨hindex, hwork, hadds⟩

private theorem activate_spec (vertices : Usize) (pivot : Fact) (finish : Usize)
    (seen : Slice Bool) (queue : Vec Fact) (hwork : WorklistAt vertices.val seen.val queue.val)
    (hpivot : Within vertices.val pivot) (hfinish : finish.val ≤ queue.val.length) :
    nonlinear_closure.activate vertices pivot finish seen queue ⦃ out =>
      WorklistAt vertices.val out.1.val out.2.val ∧
        Adds queue.val (Activated (queue.val.take finish.val) pivot) out.2.val ⦄ := by
  unfold nonlinear_closure.activate
  step with attempt_spec vertices pivot pivot seen queue hwork hpivot hpivot
    as ⟨seen', queue', hw', ha'⟩
  exact activate_loop_spec vertices pivot finish 0#usize queue.val seen' queue'
    hpivot hfinish (by simp) hw' (adds_equiv ha' (fun p => by simp [Activated]))

private def Processed (queue : List Fact) (index : Nat) : Prop :=
  ∀ left ∈ queue.take index, ∀ right ∈ queue.take index, ∀ result,
    Compose left right result → result ∈ queue

private structure SaturationAt (vertices : Nat) (seeds : List Fact)
    (state : Vec Bool × Vec Fact × Usize) : Prop where
  worklist : WorklistAt vertices state.1.val state.2.1.val
  cursor_le : state.2.2.val ≤ state.2.1.val.length
  sound : ∀ p ∈ state.2.1.val, Reach seeds seeds p
  seeds_present : ∀ p ∈ seeds, p ∈ state.2.1.val
  processed : Processed state.2.1.val state.2.2.val

private theorem saturate_queue_loop_spec (vertices : Usize) (seeds : List Fact)
    (seen : Vec Bool) (queue : Vec Fact) (index : Usize)
    (h : SaturationAt vertices.val seeds (seen, queue, index)) :
    nonlinear_closure.saturate_queue_loop vertices seen queue index ⦃ out =>
      out.val.Nodup ∧ out.val.length ≤ vertices.val * vertices.val ∧
        ∀ p, p ∈ out.val ↔ Reach seeds seeds p ⦄ := by
  unfold nonlinear_closure.saturate_queue_loop
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Vec Fact × Usize => vertices.val * vertices.val - state.2.2.val)
    (SaturationAt vertices.val seeds)
  · rintro ⟨seen, queue, cursor⟩ ⟨hwork, hcursor, hsound, hseeds, hprocessed⟩
    unfold nonlinear_closure.saturate_queue_loop.body
    dsimp only at hwork hcursor hsound hseeds hprocessed ⊢
    split
    · rename_i hlt
      have hi : cursor.val < queue.val.length := by scalar_tac
      step with Vec.index_usize_spec queue cursor hi as ⟨pivot, hpivot⟩
      have hm : pivot ∈ queue.val := by simpa only [← hpivot] using List.getElem_mem hi
      simp only [Vec.deref_mut, lift]
      step with activate_spec vertices pivot cursor seen.slice queue hwork (hwork.bounded _ hm) hi.le
        as ⟨seen', queue', hwork', ha⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = cursor.val + 1 := by scalar_tac
      have hgrows := ha.order.length_le
      have hcarrier := hwork.length_le
      have hfront : queue'.val.take next.val = queue.val.take cursor.val ++ [pivot] := by
        rw [prefix_take ha.order _ (by omega), hn, List.take_succ_eq_append_getElem hi, ← hpivot]
      refine ⟨⟨hwork', by change next.val ≤ queue'.val.length; omega, ?_, ?_, ?_⟩, by omega⟩
      · intro p hp
        rcases (ha.facts p).mp hp with hp | hself | ⟨other, hold, hordered⟩
        · exact hsound p hp
        · exact compose_reach (hsound _ hm) (hsound _ hm) hself
        · have hother := hsound _ (List.mem_of_mem_take hold)
          exact hordered.elim (compose_reach hother (hsound _ hm)) (compose_reach (hsound _ hm) hother)
      · intro p hp
        exact (ha.facts p).mpr (Or.inl (hseeds p hp))
      · intro left hl right hr result hc
        rw [hfront, List.mem_append, List.mem_singleton] at hl hr
        apply (ha.facts result).mpr
        rcases hl with hl | rfl <;> rcases hr with hr | rfl
        · exact Or.inl (hprocessed _ hl _ hr _ hc)
        · exact Or.inr (Or.inr ⟨left, hl, Or.inl hc⟩)
        · exact Or.inr (Or.inr ⟨right, hr, Or.inr hc⟩)
        · exact Or.inr (Or.inl hc)
    · rename_i hge
      have hdone : cursor.val = queue.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨hwork.unique, hwork.length_le, fun p => ⟨hsound p, ?_⟩⟩
      intro hp
      induction hp with
      | seed h => exact hseeds _ h
      | @step x y z _ hedge ih =>
        have hclosed : Processed queue.val queue.val.length := hdone ▸ hprocessed
        exact hclosed (x, y) (by simpa only [List.take_length] using ih)
          (y, z) (by simpa only [List.take_length] using hseeds _ hedge) (x, z) ⟨rfl, rfl⟩
  · exact h

private theorem saturate_queue_spec (vertices slots : Usize) (seeds : Slice Fact)
    (hslots : slots.val = vertices.val * vertices.val) (hvalid : ∀ p ∈ seeds.val, Within vertices.val p) :
    nonlinear_closure.saturate_queue vertices seeds slots ⦃ out =>
      out.val.Nodup ∧ out.val.length ≤ vertices.val * vertices.val ∧
        ∀ p, p ∈ out.val ↔ Reach seeds.val seeds.val p ⦄ := by
  unfold nonlinear_closure.saturate_queue
  step with empty_membership_spec slots as ⟨seen, hseen⟩
  simp only [Vec.deref_mut, lift]
  have hw : WorklistAt vertices.val seen.val (Vec.new Fact).val := initial_worklist (hslots ▸ hseen)
  step with publish_seeds_spec vertices seeds hvalid seen.slice (Vec.new Fact) hw
    as ⟨seen', queue, hw', ha⟩
  apply saturate_queue_loop_spec (seeds := seeds.val)
  refine ⟨hw', by simp, ?_, ?_, by simp [Processed]⟩
  · intro p hp
    exact .seed (by simpa using (ha.facts p).mp hp)
  · intro p hp
    exact (ha.facts p).mpr (Or.inr hp)

def Outcome (vertices capacity : Nat) (seeds : List Fact) : finite_closure.Completion → Prop
  | .Complete out => HasCapacity vertices capacity ∧ (∀ p ∈ seeds, Within vertices p) ∧
      out.val.Nodup ∧ out.val.length ≤ vertices * vertices ∧ (∀ p, p ∈ out.val ↔ Reach seeds seeds p)
  | .InsufficientCapacity => ¬ HasCapacity vertices capacity
  | .InvalidVertex => HasCapacity vertices capacity ∧ ¬ (∀ p ∈ seeds, Within vertices p)

theorem saturate_spec (vertices : Usize) (seeds : Slice Fact) (capacity : Usize) :
    nonlinear_closure.saturate vertices seeds capacity ⦃ Outcome vertices.val capacity.val seeds.val ⦄ := by
  unfold nonlinear_closure.saturate
  step with fits_capacity_spec vertices capacity as ⟨fits, hfits⟩
  cases fits with
  | false =>
    simp only [Bool.false_eq_true, ite_false, WP.spec_ok, Outcome]
    exact fun h => Bool.false_ne_true (hfits.mpr h.1)
  | true =>
    have hcap := hfits.mp rfl
    simp only [ite_true]
    step with Usize.mul_spec (x := vertices) (y := vertices) (by scalar_tac) as ⟨slots, hslots⟩
    have hs : slots.val = vertices.val * vertices.val := by scalar_tac
    step with max_pair_slots_spec as ⟨maxSlots, hmax⟩
    split
    · rename_i hlarge
      rw [WP.spec_ok]
      change ¬ HasCapacity vertices.val capacity.val
      have hlt : maxSlots.val < slots.val := by scalar_tac
      rw [hs, hmax] at hlt
      exact fun h => (Nat.not_lt_of_ge h.2) hlt
    · rename_i hsmall
      have hmax' : slots.val ≤ maxSlots.val := by scalar_tac
      have hc : HasCapacity vertices.val capacity.val := ⟨hcap, by simpa only [hs, hmax] using hmax'⟩
      step with valid_facts_spec seeds vertices as ⟨valid, hvalid⟩
      cases valid with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok, Outcome]
        exact ⟨hc, fun h => Bool.false_ne_true (hvalid.mpr h)⟩
      | true =>
        simp only [ite_true]
        have hv := hvalid.mp rfl
        step with saturate_queue_spec vertices slots seeds hs hv as ⟨out, hq, hn, hexact⟩
        exact ⟨hc, hv, hq, hn, hexact⟩

open RwLog RwLog.Optimized.ClosureLinearization
open RwLogVerified.FinitePlan

private theorem binary_meaning (P : Program) (key : Name) (seed : Rel)
    (hbody : P.body key = binaryBody key seed) :
    P.pairs (.call key) = nonemptyClosure (P.pairs seed) := by
  have hkey : key ∈ P.defs.map Prod.fst := by
    by_contra hn
    have hnone : P.defs.lookup key = none := by
      apply List.lookup_eq_none_iff.mpr
      intro row hrow
      apply bne_iff_ne.mpr
      intro he
      apply hn
      rw [he]
      exact List.mem_map_of_mem hrow
    simp [ProgramOf.body, hnone, binaryBody] at hbody
  let compiled := replaceBody P key (linearBody key seed)
  have hafter : compiled.body key = linearBody key seed := replaceBody_key P _ hkey
  have hmeaning := meaning_eq (M := P.sorts.interp) hbody hafter
    (fun _ => replaceBody_other P _)
  change P.meaningAt P.sorts.interp key =
    nonemptyClosure (denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) seed)
  rw [← hmeaning]
  exact linear_meaning _ hafter

private theorem reach_path (seed : PRel) (p : Optimized.Closure.GroundPair) :
    Optimized.Closure.Reach seed seed p ↔ p ∈ nonemptyClosure seed := by
  constructor
  · intro h
    induction h with
    | seed hp => exact .single hp
    | step _ he ih => exact .tail ih he
  · obtain ⟨x, y⟩ := p
    change Relation.TransGen (fun a b => (a, b) ∈ seed) x y → _
    intro h
    induction h with
    | single hp => exact .seed hp
    | tail _ he ih => exact .step ih he

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Store ticks for reading a checked seed union. The independent table
capacity also bounds the number of activations and operand pairs. -/
def closeBudget (arena : store.Store) (P : Program) : Rel → Nat
  | .call key =>
    match P.body key with
    | .or seed (.seq (.call _) (.call _)) => 1 + readFactsBudget arena.nodes.val.length seed + 1
    | _ => 0
  | _ => 0

private def CompletesExactly (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (before arena : store.Store) : finite_plan.PlanResult → Prop
  | .Complete answers => rustAnswerPairs nm arena P.sorts.interp answers = P.pairs q
  | .Unsupported | .CapacityLimit => arena.nodes.val = before.nodes.val

private theorem run_plan_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (key : Name) (seed : Rel) (seedExpr : eval.Expr) (capacity : Usize)
    (hi : Inv arena) (hbody : P.body key = binaryBody key seed)
    (hseed : ExprAt nm names arena seedExpr seed) (hr : Room arena (closeBudget arena P (.call key))) :
    (do
      let a1 ← store.Store.clear arena .A
      let (bs, a2, vertices, seeds) ←
        finite_plan.read_facts a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
      if bs then
        let result ← nonlinear_closure.saturate vertices.len seeds.deref capacity
        match result with
        | .Complete facts =>
          let (nil, a3) ← store.Store.alloc a2 .Nil
          let answers ← finite_plan.make_answers facts.deref vertices.deref nil
          ok (finite_plan.PlanResult.Complete answers, a3)
        | .InvalidVertex => ok (finite_plan.PlanResult.Unsupported, a2)
        | .InsufficientCapacity => ok (finite_plan.PlanResult.CapacityLimit, a2)
      else ok (finite_plan.PlanResult.Unsupported, a2)) ⦃ result out =>
        Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + closeBudget arena P (.call key) ∧
          CompletesExactly nm P (.call key) arena out result ⦄ := by
  have hbudget : closeBudget arena P (.call key) = 1 + readFactsBudget arena.nodes.val.length seed + 1 := by
    simp [closeBudget, hbody, binaryBody]
  rw [hbudget] at hr ⊢
  step with clear_spec arena .A hi (hr.mono (by omega)) as ⟨a1, hn1, ht1, hI1, hc, _⟩
  have hseedRoom : Room a1 (readFactsBudget a1.nodes.val.length seed) := by
    rw [hn1]
    unfold Room at hr ⊢
    omega
  have hseedCapacity : (Vec.new Fact).val.length + readFactsSlots seed ≤ Usize.max := by
    have hle := readFactsSlots_le_budget arena.nodes.val.length seed
    simp only [Vec.from_val, List.length_nil, Nat.zero_add]
    unfold Room at hr
    omega
  step with read_facts_spec a1 (Vec.new store.TermId) (Vec.new Fact) seedExpr
    hnm hI1 (hseed.extends (Extends.of_eq hn1)) (groundMemo_empty hc)
    VerticesAt.empty FactsAt.nil hseedRoom hseedCapacity as ⟨bs, a2, vertices, seeds, terms, ps, hps⟩
  have hn2 := hps.nodes.trans hn1
  have ht2 := hps.cost
  rw [hn1] at ht2
  cases bs with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hps.inv, Extends.of_eq hn2, by omega, hn2⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    obtain ⟨_, hsden⟩ := hps.supported rfl
    have hseeds : FactsAt terms seeds.deref.val ps := by simpa [Vec.deref] using hps.factsAt
    have hinj (x y : Usize) (hx : x.val < vertices.len.val) (hy : y.val < vertices.len.val)
        (hxy : decode terms x = decode terms y) : x = y :=
      decode_injective hps.vertices x y (by scalar_tac) (by scalar_tac) hxy
    have hsDen : P.pairs seed = {p | p ∈ seeds.deref.val.map (decodeFact (decode terms))} := by
      rw [facts_decode hseeds, hsden P]
    step with saturate_spec vertices.len seeds.deref capacity as ⟨result, hout⟩
    cases result with
    | InvalidVertex =>
      rw [WP.spec_ok]
      exact ⟨hps.inv, Extends.of_eq hn2, by omega, hn2⟩
    | InsufficientCapacity =>
      rw [WP.spec_ok]
      exact ⟨hps.inv, Extends.of_eq hn2, by omega, hn2⟩
    | Complete facts =>
      obtain ⟨_, hsNumeric, _, _, hreach⟩ := hout
      have hroomNil : Room a2 1 := by unfold Room at hr ⊢; omega
      step with alloc_spec a2 .Nil hps.inv trivial hroomNil as ⟨nil, out, hi', ht', _, more, hn, hnil⟩
      have hvertices : VerticesAt nm out.nodes.val vertices.deref.val terms := by
        rw [hn]
        simpa [Vec.deref] using hps.vertices.append_nodes more
      have hw (p : Fact) (hp : p ∈ facts.deref.val) : Within vertices.deref.val.length p := by
        have h := FiniteClosure.reach_within hsNumeric hsNumeric ((hreach p).mp (by
          simpa [Vec.deref] using hp))
        simpa [Vec.deref] using h
      step with make_answers_pairs out vertices.deref facts.deref nil terms P.sorts.interp
        hvertices hnil hw as ⟨answers, hanswers⟩
      refine ⟨hi', (Extends.of_eq hn2).trans ⟨more, hn⟩, by omega, ?_⟩
      change rustAnswerPairs nm out P.sorts.interp answers = P.pairs (.call key)
      rw [hanswers, binary_meaning P key seed hbody, hsDen]
      ext p
      have hmap := map_reach_iff (decode terms) hinj hsNumeric hsNumeric p
      have hfact (q : Fact) : q ∈ facts.deref.val ↔ Reach seeds.deref.val seeds.deref.val q := by
        simpa [Vec.deref] using hreach q
      simpa only [Set.mem_ofPred_eq, List.mem_map, ← hfact, ← reach_path] using hmap

/-- Recognized nonlinear plans preserve arena handles, and completed native
answers give the current source program's entire relation. -/
theorem try_close_retains_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (q : Rel) (expr : eval.Expr) (capacity : Usize)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q)
    (hr : Room arena (closeBudget arena P q)) :
    nonlinear_closure.try_close arena defs expr capacity ⦃ result out =>
      Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => out.nodes.val = arena.nodes.val ⦄ := by
  change nonlinear_closure.try_close arena defs expr capacity ⦃ result out =>
    Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
      CompletesExactly nm P q arena out result ⦄
  have unsupported :
      Inv arena ∧ Extends arena arena ∧ arena.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
        CompletesExactly nm P q arena arena .Unsupported :=
    ⟨hi, Extends.refl arena, Nat.le_add_right _ _, rfl⟩
  unfold nonlinear_closure.try_close
  cases hq <;> try exact (WP.spec_ok _).mpr unsupported
  rename_i index
  dsimp only
  split
  · exact (WP.spec_ok _).mpr unsupported
  · rename_i hbound
    have hindex : index.val < defs.val.length := by scalar_tac
    step with Slice.index_usize_spec defs index hindex as ⟨body, hraw⟩
    have hexpr := hP index.val
    rw [List.getElem?_eq_getElem hindex, ← hraw] at hexpr
    generalize hbody : P.body (names index.val) = sourceBody at hexpr
    cases hexpr <;> try exact (WP.spec_ok _).mpr unsupported
    case or hseed hstep =>
      cases hstep <;> try exact (WP.spec_ok _).mpr unsupported
      case seq hleft hright =>
        cases hleft <;> try exact (WP.spec_ok _).mpr unsupported
        case call left =>
          cases hright <;> try exact (WP.spec_ok _).mpr unsupported
          case call right =>
            step with usize_ne_spec left index as ⟨different, hdifferent⟩
            cases different with
            | true =>
              rw [ite_eq_left (rfl : (true : Bool) = true)]
              exact (WP.spec_ok _).mpr unsupported
            | false =>
              rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
              have heq : left = index := by
                by_contra hne
                simp [hne] at hdifferent
              subst left
              step with usize_ne_spec right index as ⟨different, hdifferent⟩
              cases different with
              | true =>
                rw [ite_eq_left (rfl : (true : Bool) = true)]
                exact (WP.spec_ok _).mpr unsupported
              | false =>
                rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
                have heq : right = index := by
                  by_contra hne
                  simp [hne] at hdifferent
                subst right
                exact run_plan_spec hnm arena P (names index.val) _ _ capacity hi hbody hseed hr

theorem try_close_spec (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (q : Rel) (expr : eval.Expr) (capacity : Usize)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q)
    (hr : Room arena (closeBudget arena P q)) :
    nonlinear_closure.try_close arena defs expr capacity ⦃ result out =>
      Inv out ∧ Extends arena out ∧ out.ticks.val ≤ arena.ticks.val + closeBudget arena P q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm out P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => True ⦄ := by
  refine WP.spec_mono (try_close_retains_spec hnm arena defs P q expr capacity hi hP hq hr) ?_
  rintro ⟨result, out⟩ ⟨hout, he, ht, hresult⟩
  exact ⟨hout, he, ht, by cases result <;> first | exact hresult | trivial⟩

end RwLogVerified.NonlinearClosure
