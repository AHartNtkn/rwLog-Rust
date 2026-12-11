import RwLogVerified.SeparatorSource

/-!
# Reusable source separator sessions

A session keeps a closed path table and the original arena handles. Checked
boundary restrictions inspect the retained cells in either orientation.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SeparatorSession

open RwLogVerified.FiniteClosure (Fact Within decodeFact)
open RwLogVerified.FinitePlan (VerticesAt GroundAt decode decode_injective)
open RwLogVerified.SeparatorPath (PathAt StageAt Reach ValidKey LookupAt
  suffixAt cacheCells)
open RwLogVerified.SeparatorSource (FactorAt Endpoint StageMatches readBudget)
open RwLog.Optimized.FiniteJoinPlan (chain)
open rwlog_core.separator_source.session

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure SessionAt (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (session : Session) (terms : List GTerm) : Prop where
  inv : Inv session.arena
  vertices : VerticesAt nm session.arena.nodes.val session.vertices.val terms
  path : PathAt session.path
  width : session.path.finish.val.length = session.vertices.val.length
  root : session.suffix.val = session.path.stages.val.length
  closed : session.suffix.val < session.path.completed.val.length
  source : P.pairs q = {pair | ∃ raw : Fact, Endpoint session.path raw ∧
    decodeFact (decode terms) raw = pair}

def SourcePost (arena : store.Store) (P : Program) (q : Rel) (allowance : Nat) :
    Start → Prop
  | .Ready session =>
    session.arena.nodes.val = arena.nodes.val ∧
      session.arena.ticks.val ≤ arena.ticks.val + allowance ∧
      ∃ terms, SessionAt nm P q session terms
  | .Unsupported out | .CapacityLimit out =>
    Inv out ∧ out.nodes.val = arena.nodes.val ∧ out.ticks.val ≤ arena.ticks.val + allowance

def startupBudget (arena : store.Store) (q : Rel) : Nat :=
  1 + readBudget arena.nodes.val.length q

private theorem spec_result {α : Type} {operation : Result α} {p : α → Prop}
    (h : WP.spec operation p) : ∃ value, operation = ok value ∧ p value := by
  cases operation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem compiled_shapes {width : Nat} {stages : List separator_path.Stage}
    {parts : List (Vec Fact)} (h : List.Forall₂ (StageMatches width) stages parts) :
    ∀ stage ∈ stages, StageAt stage.allow.val.length stage := by
  induction h with
  | nil => simp
  | cons hstage _ ih =>
    intro stage hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hstage.valid.allowSize.symm ▸ hstage.valid
    · exact ih stage hm

private theorem usize_bound (n : Usize) : n.val ≤ Usize.max := by scalar_tac

private theorem build_spec (arena : store.Store) (P : Program) (q : Rel)
    (vertices : Vec store.TermId) (parts : Slice (Vec Fact)) (limits : separator_source.Limits)
    (terms : List GTerm) (meanings : List PRel) (hi : Inv arena)
    (hv : VerticesAt nm arena.nodes.val vertices.val terms)
    (hsource : List.Forall₂ (FactorAt terms) parts.val meanings) (hn : meanings ≠ [])
    (hdenote : P.pairs q = chain meanings) :
    build arena vertices parts limits ⦃ result => SourcePost (nm := nm) arena P q 0 result ⦄ := by
  have capped : SourcePost (nm := nm) arena P q 0 (.CapacityLimit arena) := ⟨hi, rfl, by omega⟩
  unfold build
  dsimp only
  step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
  split
  · exact (WP.spec_ok _).mpr capped
  step with SeparatorSource.compile_spec parts vertices.len limits.facts_per_factor as ⟨compiled, hcompiled⟩
  cases compiled with
  | none => exact (WP.spec_ok _).mpr capped
  | some stages =>
    have hs : List.Forall₂ (StageMatches vertices.len.val) stages.val parts.val := hcompiled
    step with SeparatorSource.all_allowed_spec vertices.len as ⟨finish, hfinish⟩
    step with SeparatorPath.start_spec stages finish limits.cells (compiled_shapes hs) as ⟨start, hstart⟩
    cases start with
    | Invalid | CapacityLimit => exact (WP.spec_ok _).mpr capped
    | Ready path =>
      obtain ⟨hpath, hstages, hmask, _, _, hc⟩ := hstart
      step with SeparatorSource.complete_spec path hpath
        as ⟨ready, hready, hstageReady, hmaskReady, hdone⟩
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
        unfold cacheCells at hc
        rw [← hwidthFinish] at hc
        exact hbase.trans hc
      have hmax := usize_bound limits.cells
      obtain ⟨collected, _, hcollected⟩ := spec_result
        (SeparatorSource.collect_spec ready vertices.len hready (by omega) hwidthReady
          (hsize.trans hmax))
      cases collected with
      | none => exact hcollected.elim
      | some facts =>
        have hquery : List.Forall₂ (StageMatches vertices.val.length) ready.stages.val parts.val := by
          rw [hstageReady, hstages, ← hwidth]
          exact hs
        have hfinish' : ready.finish.val = List.replicate vertices.val.length true := by
          rw [hmaskReady, hmask, hfinish, hwidth]
        have hd := SeparatorSource.decoded_projection hv ready facts.val hquery
          hsource hn hfinish' hcollected
        have hsession : SessionAt nm P q ⟨arena, vertices, ready, stages.len⟩ terms := by
          refine ⟨hi, hv, hready, hwidthReady.symm.trans hwidth, ?_, ?_, ?_⟩
          · change stages.len.val = ready.stages.val.length
            rw [hstageReady, hstages]
            scalar_tac
          · change stages.len.val < ready.completed.val.length
            rw [hstageReady, hstages] at hdone
            rw [Vec.len_val]
            change stages.val.length < ready.completed.val.length
            rw [hdone]
            exact Nat.lt_succ_self _
          · change P.pairs q = {pair | ∃ raw : Fact, Endpoint ready raw ∧ decodeFact (decode terms) raw = pair}
            rw [hdenote, ← hd]
            have hf : ∀ fact, fact ∈ facts.val ↔ Endpoint ready fact := hcollected
            ext pair
            simp only [Set.mem_ofPred_eq, List.mem_map, hf]
        have hout : SourcePost (nm := nm) arena P q 0
            (.Ready ⟨arena, vertices, ready, stages.len⟩) :=
          ⟨rfl, Nat.le_add_right _ _, terms, hsession⟩
        exact hout

/-- Successful startup retains the exact original term arena and one closed
table for the immutable source query. Declines retain the original nodes. -/
theorem open_spec (hnm : Function.Injective nm) (arena : store.Store) (P : Program)
    (q : Rel) (source : eval.Expr) (limits : separator_source.Limits) (hi : Inv arena)
    (hq : ExprAt nm names arena source q) (hr : Room arena (startupBudget arena q)) :
    Session.open arena source limits ⦃ result => SourcePost (nm := nm) arena P q (startupBudget arena q) result ⦄ := by
  have refused (r : Rel) :
      (ok (.Unsupported arena) : Result Start) ⦃ result =>
        SourcePost (nm := nm) arena P r (startupBudget arena r) result ⦄ :=
    (WP.spec_ok _).mpr ⟨hi, rfl, Nat.le_add_right _ _⟩
  unfold Session.open
  cases hq <;> try (simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact refused _)
  case seq ha hb =>
    rename_i left right a b
    simp only [bind_ok, ↓reduceIte]
    have capped : SourcePost (nm := nm) arena P (.seq a b) (startupBudget arena (.seq a b))
        (.CapacityLimit arena) := ⟨hi, rfl, Nat.le_add_right _ _⟩
    step with RwLogVerified.ProducerStreams.max_slots_spec as ⟨limit, hlimit⟩
    split
    · exact (WP.spec_ok _).mpr capped
    split
    · exact (WP.spec_ok _).mpr capped
    split
    · exact (WP.spec_ok _).mpr capped
    have hallow : Room arena 1 := hr.mono (by unfold startupBudget; omega)
    step with clear_spec arena .A hi hallow as ⟨cleared, hnodes, hticks, hI, hclear, _⟩
    have hroomRead : Room cleared (readBudget cleared.nodes.val.length (.seq a b)) := by
      rw [hnodes]
      unfold startupBudget at hr
      unfold Room at hr ⊢
      omega
    step with SeparatorSource.read_chain_spec hnm cleared P (.seq a b) (.Seq left right)
      (Vec.new store.TermId) (Vec.new (Vec Fact)) limits [] hI
      ((ExprAt.seq ha hb).extends (Extends.of_eq hnodes)) (FinitePlan.groundMemo_empty hclear)
      VerticesAt.empty (by simp) hroomRead as ⟨status, readArena, vertices, parts, terms, hread⟩
    have hn := hread.nodes.trans hnodes
    have hspent := hread.ticks
    rw [hnodes] at hspent
    have hs : readArena.ticks.val ≤ arena.ticks.val + startupBudget arena (.seq a b) := by
      unfold startupBudget
      omega
    cases status with
    | Unsupported | CapacityLimit =>
      exact (WP.spec_ok _).mpr ⟨hread.inv, hn, hs⟩
    | Ready =>
      obtain ⟨added, meanings, hparts, hm, hnonempty, hsem⟩ := hread.relation
      have hsrc : List.Forall₂ (FactorAt terms) parts.deref.val meanings := by
        have he : parts.val = added := by simpa using hparts
        simpa only [Vec.deref, Slice.from_val, he] using hm
      apply WP.spec_mono (build_spec readArena P (.seq a b) vertices parts.deref limits terms
        meanings hread.inv hread.vertices hsrc hnonempty hsem)
      intro result hresult
      cases result with
      | Ready session =>
        exact ⟨hresult.1.trans hn, hresult.2.1.trans (by simpa using hs), hresult.2.2⟩
      | Unsupported out | CapacityLimit out =>
        exact ⟨hresult.1, hresult.2.1.trans hn, hresult.2.2.trans (by simpa using hs)⟩

def Oriented (path : separator_path.Path) (suffix : Usize) (facing : From)
    (pin candidate : Usize) : Prop :=
  match facing with
  | .Left => Reach path.finish.val (suffixAt path.stages.val suffix.val) pin.val candidate.val
  | .Right => Reach path.finish.val (suffixAt path.stages.val suffix.val) candidate.val pin.val

def Live (positions : List Usize) (width : Nat) : Prop :=
  ∀ position ∈ positions, position.val < width

private theorem positions_live_loop_spec (positions : Slice Usize) (width cursor : Usize)
    (hcursor : cursor.val ≤ positions.val.length) (hseen : Live (positions.val.take cursor.val) width.val) :
    positions_live_loop positions width cursor ⦃ valid => valid = true ↔ Live positions.val width.val ⦄ := by
  unfold positions_live_loop
  apply loop.spec_decr_nat (fun p : Usize => positions.val.length - p.val)
    (fun p => p.val ≤ positions.val.length ∧ Live (positions.val.take p.val) width.val)
  · intro p ⟨hle, hm⟩
    unfold positions_live_loop.body
    dsimp only
    split
    · have hi : p.val < positions.val.length := by scalar_tac
      step with Slice.index_usize_spec positions p hi as ⟨position, hs⟩
      split
      · have hbad : width.val ≤ position.val := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨fun e => (Bool.false_ne_true e).elim,
          fun h => (Nat.not_lt_of_ge hbad (h position (hs ▸ List.getElem_mem hi))).elim⟩
      · have hgood : position.val < width.val := by scalar_tac
        step with Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val = p.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hnext, List.take_succ_eq_append_getElem hi, ← hs]
        intro other hother
        rcases List.mem_append.mp hother with h | h
        · exact hm other h
        · obtain rfl := List.mem_singleton.mp h
          exact hgood
    · have he : p.val = positions.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨fun _ => by simpa only [he, List.take_length] using hm, fun _ => rfl⟩
  · exact ⟨hcursor, hseen⟩

private theorem positions_live_spec (positions : Slice Usize) (width : Usize) :
    positions_live positions width ⦃ valid => valid = true ↔ Live positions.val width.val ⦄ :=
  positions_live_loop_spec positions width 0#usize (by simp) (by simp [Live])

private theorem fits_lookups_spec (pins candidates limit : Usize) :
    fits_lookups pins candidates limit ⦃ fits => fits = true ↔ candidates.val * pins.val ≤ limit.val ⦄ := by
  unfold fits_lookups
  split
  · rename_i hz
    subst pins
    rw [WP.spec_ok]
    simp
  · have hnz : pins.val ≠ 0 := by scalar_tac
    step with Usize.div_spec limit (y := pins) hnz as ⟨room, hroom⟩
    rw [decide_eq_true_eq]
    change candidates.val ≤ room.val ↔ _
    rw [hroom]
    exact Nat.le_div_iff_mul_le (Nat.zero_lt_of_ne_zero hnz)
private theorem matches_pin_spec (path : separator_path.Path) (suffix : Usize) (facing : From)
    (pin candidate : Usize) (h : PathAt path) (hs : suffix.val ≤ path.stages.val.length)
    (hclosed : suffix.val < path.completed.val.length) (hp : pin.val < path.finish.val.length)
    (hc : candidate.val < path.finish.val.length) :
    matches_pin path suffix facing pin candidate ⦃ accept => accept = true ↔ Oriented path suffix facing pin candidate ⦄ := by
  unfold matches_pin Oriented
  cases facing <;> dsimp only
  all_goals
    step with SeparatorPath.lookup_spec _ _ _ _ h as ⟨value, hv⟩
    cases value with
    | Invalid => exact (hv ⟨hs, by first | exact hp | exact hc, by first | exact hp | exact hc⟩).elim
    | Pending => exact (Nat.not_le_of_gt hclosed hv.2).elim
    | Known bit =>
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact (WP.spec_ok _).mpr hv.2.2

def ProbeAt (path : separator_path.Path) (suffix : Usize) (facing : From)
    (pins : List Usize) (candidate : Usize) (accepted : Bool) (tested : Usize) : Prop :=
  (accepted = true ↔ ∃ pin ∈ pins, Oriented path suffix facing pin candidate) ∧
    tested.val ≤ pins.length ∧ (accepted = false → tested.val = pins.length)

private theorem probe_loop_spec (path : separator_path.Path) (suffix : Usize) (facing : From)
    (pins : Slice Usize) (candidate examined : Usize) (h : PathAt path)
    (hs : suffix.val ≤ path.stages.val.length) (hclosed : suffix.val < path.completed.val.length)
    (hp : Live pins.val path.finish.val.length) (hc : candidate.val < path.finish.val.length)
    (hstart : examined.val ≤ pins.val.length)
    (hseen : ∀ pin ∈ pins.val.take examined.val, ¬ Oriented path suffix facing pin candidate) :
    probe_loop path suffix facing pins candidate examined ⦃ accepted tested =>
      ProbeAt path suffix facing pins.val candidate accepted tested ⦄ := by
  unfold probe_loop
  apply loop.spec_decr_nat (fun p : Usize => pins.val.length - p.val)
    (fun p => p.val ≤ pins.val.length ∧
      ∀ pin ∈ pins.val.take p.val, ¬ Oriented path suffix facing pin candidate)
  · intro p ⟨hle, hm⟩
    unfold probe_loop.body
    dsimp only
    split
    · have hi : p.val < pins.val.length := by scalar_tac
      step with Slice.index_usize_spec pins p hi as ⟨pin, hpin⟩
      have hmem : pin ∈ pins.val := hpin ▸ List.getElem_mem hi
      step with matches_pin_spec path suffix facing pin candidate h hs hclosed (hp pin hmem) hc
        as ⟨yes, hy⟩
      step with Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = p.val + 1 := by scalar_tac
      split
      · rename_i ht
        apply (WP.spec_ok _).mpr
        change ProbeAt path suffix facing pins.val candidate true next
        exact ⟨⟨fun _ => ⟨pin, hmem, hy.mp ht⟩, fun _ => rfl⟩, by omega,
          fun he => (by contradiction)⟩
      · rename_i hf
        rw [WP.spec_ok]
        have hstep : next.val ≤ pins.val.length := by omega
        have hdecr : pins.val.length - next.val < pins.val.length - p.val := by omega
        refine ⟨hstep, ?_, hdecr⟩
        rw [hn, List.take_succ_eq_append_getElem hi, ← hpin]
        intro other hother
        rcases List.mem_append.mp hother with hold | hnew
        · exact hm other hold
        · obtain rfl := List.mem_singleton.mp hnew
          exact fun hr => hf (hy.mpr hr)
    · have he : p.val = pins.val.length := by scalar_tac
      have hm' : ∀ pin ∈ pins.val, ¬ Oriented path suffix facing pin candidate := by
        simpa only [he, List.take_length] using hm
      exact (WP.spec_ok _).mpr ⟨⟨fun e => (Bool.false_ne_true e).elim,
        fun ⟨pin, hmem, hrel⟩ => (hm' pin hmem hrel).elim⟩, hle, fun _ => he⟩
  · exact ⟨hstart, hseen⟩

private theorem probe_spec (path : separator_path.Path) (suffix : Usize) (facing : From)
    (pins : Slice Usize) (candidate : Usize) (h : PathAt path)
    (hs : suffix.val ≤ path.stages.val.length) (hclosed : suffix.val < path.completed.val.length)
    (hp : Live pins.val path.finish.val.length) (hc : candidate.val < path.finish.val.length) :
    probe path suffix facing pins candidate ⦃ accepted tested =>
      ProbeAt path suffix facing pins.val candidate accepted tested ⦄ :=
  probe_loop_spec path suffix facing pins candidate 0#usize h hs hclosed hp hc (by simp) (by simp)


def Selected (vertices : List store.TermId) (path : separator_path.Path) (suffix : Usize)
    (facing : From) (pins candidates : List Usize) (id : store.TermId) : Prop :=
  ∃ candidate ∈ candidates, vertices[candidate.val]? = some id ∧
    ∃ pin ∈ pins, Oriented path suffix facing pin candidate

private theorem push_selected_spec (vertices : Vec store.TermId) (terms : Vec store.TermId)
    (candidate : Usize) (yes : Bool) (hc : candidate.val < vertices.val.length)
    (hroom : terms.val.length < Usize.max) :
    (if yes then do
      let id ← Vec.index_usize vertices candidate
      Vec.push terms id
    else ok terms) ⦃ emitted => emitted.val = terms.val ++ (if yes then [vertices.val[candidate.val]] else []) ⦄ := by
  cases yes
  · exact (WP.spec_ok _).mpr (by simp)
  · simp only [ite_true]
    step with Vec.index_usize_spec vertices candidate hc as ⟨id, hi⟩
    step with Vec.push_spec terms id hroom as ⟨emitted, he⟩
    simpa only [hi] using he

private def ProjectLoopAt (vertices : Vec store.TermId) (path : separator_path.Path)
    (suffix : Usize) (facing : From) (pins candidates : List Usize) (out : Vec store.TermId)
    (lookups cursor : Usize) : Prop :=
  cursor.val ≤ candidates.length ∧ out.val.length ≤ cursor.val ∧
    lookups.val ≤ cursor.val * pins.length ∧
    ∀ id, id ∈ out.val ↔ Selected vertices.val path suffix facing pins (candidates.take cursor.val) id

private theorem project_loop_spec (vertices : Vec store.TermId) (path : separator_path.Path)
    (suffix : Usize) (facing : From) (pins candidates : Slice Usize) (out : Vec store.TermId)
    (lookups cursor : Usize) (h : PathAt path) (hw : path.finish.val.length = vertices.val.length)
    (hs : suffix.val ≤ path.stages.val.length) (hclosed : suffix.val < path.completed.val.length)
    (hp : Live pins.val vertices.val.length) (hc : Live candidates.val vertices.val.length)
    (hbudget : candidates.val.length * pins.val.length ≤ Usize.max)
    (hstate : ProjectLoopAt vertices path suffix facing pins.val candidates.val out lookups cursor) :
    Session.project_loop vertices path suffix facing pins candidates out lookups cursor ⦃ result tested =>
      result.val.length ≤ candidates.val.length ∧ tested.val ≤ candidates.val.length * pins.val.length ∧
      ∀ id, id ∈ result.val ↔ Selected vertices.val path suffix facing pins.val candidates.val id ⦄ := by
  unfold Session.project_loop
  apply loop.spec_decr_nat (fun state : Vec store.TermId × Usize × Usize =>
      candidates.val.length - state.2.2.val)
    (fun state => ProjectLoopAt vertices path suffix facing pins.val candidates.val
      state.1 state.2.1 state.2.2)
  · rintro ⟨terms, examined, next⟩ ⟨hle, hterms, hcost, hmatch⟩
    change next.val ≤ candidates.val.length at hle
    change terms.val.length ≤ next.val at hterms
    change examined.val ≤ next.val * pins.val.length at hcost
    change ∀ id, id ∈ terms.val ↔ Selected vertices.val path suffix facing pins.val
      (candidates.val.take next.val) id at hmatch
    unfold Session.project_loop.body
    dsimp only
    split
    · have hi : next.val < candidates.val.length := by scalar_tac
      have hstep : (next.val + 1) * pins.val.length ≤ candidates.val.length * pins.val.length :=
        Nat.mul_le_mul_right _ (by omega)
      step with Slice.index_usize_spec candidates next hi as ⟨candidate, hcandidate⟩
      have hmem : candidate ∈ candidates.val := hcandidate ▸ List.getElem_mem hi
      have hlive := hc candidate hmem
      step with probe_spec path suffix facing pins candidate h hs hclosed (hw.symm ▸ hp)
        (hw.symm ▸ hlive) as ⟨yes, probes, hprobe⟩
      have hsum : examined.val + probes.val ≤ (next.val + 1) * pins.val.length := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hcost hprobe.2.1
      have hsafe := hsum.trans (hstep.trans hbudget)
      step with Usize.add_spec (x := examined) (y := probes) hsafe as ⟨total, htotal⟩
      have hroom := hterms.trans_lt (hi.trans_le candidates.length_ineq)
      step with push_selected_spec vertices terms candidate yes hlive hroom as ⟨emitted, he⟩
      step with Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have ha : after.val = next.val + 1 := by scalar_tac
      have hn : emitted.val.length ≤ after.val := by cases yes <;> simp [he] <;> omega
      change total.val = examined.val + probes.val at htotal
      refine ⟨⟨by omega, hn, by simpa only [htotal, ha] using hsum, ?_⟩, by omega⟩
      intro id
      have htake : candidates.val.take (next.val + 1) = candidates.val.take next.val ++ [candidate] :=
        hcandidate.symm ▸ List.take_succ_eq_append_getElem hi
      rw [he, List.mem_append, hmatch, ha, htake]
      have hnew : id ∈ (if yes then [vertices.val[candidate.val]] else []) ↔
          vertices.val[candidate.val]? = some id ∧
            ∃ pin ∈ pins.val, Oriented path suffix facing pin candidate := by
        rw [← hprobe.1, List.getElem?_eq_getElem hlive]
        cases yes <;> simp [eq_comm]
      rw [hnew]
      constructor
      · rintro (⟨old, hold, hlookup, hpins⟩ | ⟨hlookup, hpins⟩)
        · exact ⟨old, List.mem_append.mpr (Or.inl hold), hlookup, hpins⟩
        · exact ⟨candidate, List.mem_append.mpr (Or.inr (by simp)), hlookup, hpins⟩
      · rintro ⟨found, hfound, hlookup, hpins⟩
        rcases List.mem_append.mp hfound with hold | hnew
        · exact Or.inl ⟨found, hold, hlookup, hpins⟩
        · obtain rfl := List.mem_singleton.mp hnew
          exact Or.inr ⟨hlookup, hpins⟩
    · have he : next.val = candidates.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨by omega, he ▸ hcost,
        by simpa only [he, List.take_length] using hmatch⟩
  · exact hstate

def OrientedPair (facing : From) (pin candidate : GTerm) : GTerm × GTerm :=
  match facing with
  | .Left => (pin, candidate)
  | .Right => (candidate, pin)

theorem SessionAt.reach_pair {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (left right : Usize)
    (hl : left.val < session.vertices.val.length) (hr : right.val < session.vertices.val.length) :
    Reach session.path.finish.val session.path.stages.val left.val right.val ↔
      (decode terms left, decode terms right) ∈ P.pairs q := by
  rw [h.source]
  constructor
  · intro reach
    exact ⟨(left, right), ⟨⟨h.width.symm ▸ hl, h.width.symm ▸ hr⟩, reach⟩, rfl⟩
  · rintro ⟨⟨x, z⟩, ⟨⟨hx, hz⟩, reach⟩, he⟩
    change (decode terms x, decode terms z) = (decode terms left, decode terms right) at he
    obtain ⟨heX, heZ⟩ := Prod.mk.inj he
    have ex := decode_injective h.vertices x left (h.width ▸ hx) hl heX
    have ez := decode_injective h.vertices z right (h.width ▸ hz) hr heZ
    subst x z
    exact reach

theorem SessionAt.oriented_pair {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (facing : From) (pin candidate : Usize)
    (hp : pin.val < session.vertices.val.length) (hc : candidate.val < session.vertices.val.length) :
    Oriented session.path session.suffix facing pin candidate ↔
      OrientedPair facing (decode terms pin) (decode terms candidate) ∈ P.pairs q := by
  cases facing <;> simp only [Oriented, h.root, SeparatorPath.suffix_full, OrientedPair]
  · exact h.reach_pair pin candidate hp hc
  · exact h.reach_pair candidate pin hc hp

def Restricted (P : Program) (q : Rel) (terms : List GTerm) (facing : From)
    (pins candidates : List Usize) (ground : GTerm) : Prop :=
  ∃ candidate ∈ candidates, decode terms candidate = ground ∧
    ∃ pin ∈ pins, OrientedPair facing (decode terms pin) ground ∈ P.pairs q

def TermsAt (nm : Option Nat → Sym) (arena : store.Store) (handles : List store.TermId)
    (ground : GTerm) : Prop :=
  ∃ id ∈ handles, GroundAt nm arena.nodes.val id.val ground

private theorem selected_source {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (facing : From) (pins candidates : List Usize)
    (out : List store.TermId) (hp : Live pins session.vertices.val.length)
    (hc : Live candidates session.vertices.val.length)
    (hselected : ∀ id, id ∈ out ↔ Selected session.vertices.val session.path session.suffix
      facing pins candidates id) :
    ∀ ground, TermsAt nm session.arena out ground ↔ Restricted P q terms facing pins candidates ground := by
  intro ground
  constructor
  · rintro ⟨id, hid, hg⟩
    obtain ⟨candidate, hcandidate, hlookup, pin, hpin, hr⟩ := (hselected id).mp hid
    obtain ⟨interpreted, hterm, hground⟩ := h.vertices.lookup hlookup
    have he : decode terms candidate = ground := by
      simp only [decode, hterm, Option.getD_some]
      exact hground.unique hg
    refine ⟨candidate, hcandidate, he, pin, hpin, ?_⟩
    rw [← he]
    exact (h.oriented_pair facing pin candidate (hp pin hpin) (hc candidate hcandidate)).mp hr
  · rintro ⟨candidate, hcandidate, he, pin, hpin, hr⟩
    have hlive := hc candidate hcandidate
    have hlookup := List.getElem?_eq_getElem hlive
    obtain ⟨interpreted, hterm, hground⟩ := h.vertices.lookup hlookup
    have ht : interpreted = ground := by simpa only [decode, hterm, Option.getD_some] using he
    refine ⟨session.vertices.val[candidate.val], ?_, ht ▸ hground⟩
    apply (hselected _).mpr
    exact ⟨candidate, hcandidate, hlookup, pin, hpin,
      (h.oriented_pair facing pin candidate (hp pin hpin) hlive).mpr (he.symm ▸ hr)⟩

def ProjectionAt (nm : Option Nat → Sym) (P : Program) (q : Rel) (session : Session)
    (terms : List GTerm) (facing : From) (pins candidates : List Usize)
    (limit : Nat) : Projection → Prop
  | .WorkLimit =>
    ¬ (pins.length ≤ ProducerStreams.maxSlots ∧ candidates.length ≤ ProducerStreams.maxSlots ∧
      candidates.length * pins.length ≤ limit)
  | .InvalidBoundary =>
    ¬ (Live pins session.vertices.val.length ∧ Live candidates session.vertices.val.length)
  | .Complete handles lookups =>
    Live pins session.vertices.val.length ∧ Live candidates session.vertices.val.length ∧
      handles.val.length ≤ candidates.length ∧
      lookups.val ≤ candidates.length * pins.length ∧ candidates.length * pins.length ≤ limit ∧
      (∀ id, id ∈ handles.val ↔ Selected session.vertices.val session.path session.suffix
        facing pins candidates id) ∧
      ∀ ground, TermsAt nm session.arena handles.val ground ↔ Restricted P q terms facing pins candidates ground

/-- An admitted projection reads cached entries in either orientation.
Each retained-pair membership test uses one charged lookup. The extracted
operation returns no replacement state, so later projections use the same cache. -/
theorem project_spec {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (facing : From) (pins candidates : Slice Usize)
    (limit : Usize) :
    session.project facing pins candidates limit ⦃ result =>
      ProjectionAt nm P q session terms facing pins.val candidates.val limit.val result ⦄ := by
  unfold Session.project
  dsimp only
  step with ProducerStreams.max_slots_spec as ⟨cap, hcap⟩
  split
  · exact (WP.spec_ok _).mpr (fun hh => by have := hh.1; scalar_tac)
  split
  · exact (WP.spec_ok _).mpr (fun hh => by have := hh.2.1; scalar_tac)
  step with fits_lookups_spec pins.len candidates.len limit as ⟨fits, hfits⟩
  have hfit : fits = true ↔ candidates.val.length * pins.val.length ≤ limit.val := by
    simpa using hfits
  split
  · rename_i hy
    have hlimit := hfit.mp hy
    have hmax : limit.val ≤ Usize.max := by scalar_tac
    step with positions_live_spec pins session.vertices.len as ⟨validPins, hvalidPins⟩
    have hleft : validPins = true ↔ Live pins.val session.vertices.val.length := by simpa using hvalidPins
    split
    · rename_i hp
      step with positions_live_spec candidates session.vertices.len as ⟨validCandidates, hvalidCandidates⟩
      have hright : validCandidates = true ↔ Live candidates.val session.vertices.val.length := by
        simpa using hvalidCandidates
      split
      · rename_i hc
        have hpins := hleft.mp hp
        have hcands := hright.mp hc
        have hstart : ProjectLoopAt session.vertices session.path session.suffix facing pins.val
            candidates.val (Vec.new store.TermId) 0#usize 0#usize := by
          simp [ProjectLoopAt, Selected]
        step with project_loop_spec session.vertices session.path session.suffix facing pins candidates
          (Vec.new store.TermId) 0#usize 0#usize h.path h.width h.root.le h.closed hpins hcands
          (hlimit.trans hmax) hstart as ⟨handles, lookups, hlen, htested, hselected⟩
        exact ⟨hpins, hcands, hlen, htested, hlimit, hselected,
          selected_source h facing pins.val candidates.val handles.val hpins hcands hselected⟩
      · rename_i hn
        exact (WP.spec_ok _).mpr (fun hh => hn (hright.mpr hh.2))
    · rename_i hn
      exact (WP.spec_ok _).mpr (fun hh => hn (hleft.mpr hh.1))
  · rename_i hn
    exact (WP.spec_ok _).mpr (fun hh => hn (hfit.mpr hh.2.2))

/-- Two observations share the same closed rows and their original arena handles. -/
theorem two_projections_spec {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (first second : From)
    (pins candidates laterPins laterCandidates : Slice Usize) (firstLimit secondLimit : Usize) :
    (do
      let a ← session.project first pins candidates firstLimit
      let b ← session.project second laterPins laterCandidates secondLimit
      ok (a, b)) ⦃ a b =>
        ProjectionAt nm P q session terms first pins.val candidates.val firstLimit.val a ∧
        ProjectionAt nm P q session terms second laterPins.val laterCandidates.val secondLimit.val b ⦄ := by
  step with project_spec h first pins candidates firstLimit as ⟨a, ha⟩
  step with project_spec h second laterPins laterCandidates secondLimit as ⟨b, hb⟩
  exact ⟨ha, hb⟩


def PinAt (vertices : List store.TermId) (target : store.TermId) (limit : Usize) :
    Pin → Nat → Prop
  | .Found position probes, cost =>
    vertices[position.val]? = some target ∧ target ∉ vertices.take position.val ∧
      probes.val = position.val + 1 ∧ probes.val ≤ limit.val ∧ cost = probes.val
  | .Missing probes, cost =>
    target ∉ vertices ∧ probes.val = vertices.length ∧ probes.val ≤ limit.val ∧ cost = probes.val
  | .WorkLimit probes, cost =>
    target ∉ vertices.take limit.val ∧ limit.val < vertices.length ∧
      probes.val = limit.val ∧ cost = probes.val

private def PinLoopAt (original session : Session) (cursor : Usize) (target : store.TermId)
    (limit : Usize) : Prop :=
  session.vertices = original.vertices ∧ session.path = original.path ∧
    session.suffix = original.suffix ∧ cursor.val ≤ session.vertices.val.length ∧
    cursor.val ≤ limit.val ∧ target ∉ session.vertices.val.take cursor.val ∧
    Kept original.arena session.arena cursor.val

private theorem pin_loop_spec (original session : Session) (target : store.TermId)
    (limit cursor : Usize) (hr : Room original.arena limit.val)
    (hstate : PinLoopAt original session cursor target limit) :
    Session.pin_loop session target limit cursor ⦃ result arena vertices path suffix =>
      vertices = original.vertices ∧ path = original.path ∧ suffix = original.suffix ∧
      ∃ cost, Kept original.arena arena cost ∧ PinAt original.vertices.val target limit result cost ⦄ := by
  unfold Session.pin_loop
  apply loop.spec_decr_nat (fun state : Session × Usize => original.vertices.val.length - state.2.val)
    (fun state => PinLoopAt original state.1 state.2 target limit)
  · rintro ⟨state, pos⟩ ⟨hv, hp, hs, hwidth, hlimit, hmiss, hkept⟩
    change state.vertices = original.vertices at hv
    change state.path = original.path at hp
    change state.suffix = original.suffix at hs
    change pos.val ≤ state.vertices.val.length at hwidth
    change pos.val ≤ limit.val at hlimit
    change target ∉ state.vertices.val.take pos.val at hmiss
    change Kept original.arena state.arena pos.val at hkept
    unfold Session.pin_loop.body
    dsimp only
    split
    · have hi : pos.val < state.vertices.val.length := by scalar_tac
      split
      · rename_i he
        apply (WP.spec_ok _).mpr
        refine ⟨hv, hp, hs, pos.val, hkept, ?_⟩
        exact ⟨by simpa only [he, hv] using hmiss, by simpa only [he, hv] using hi,
          congrArg UScalar.val he, rfl⟩
      · have hlt : pos.val < limit.val := by scalar_tac
        have hr1 : Room state.arena 1 := by
          unfold Room at hr ⊢
          have ht := hkept.ticks
          omega
        step with Vec.index_usize_spec state.vertices pos hi as ⟨id, hid⟩
        step with same_spec state.arena id target hkept.inv hr1 as ⟨same, nextArena, hsame, hnext⟩
        have hkeep : Kept original.arena nextArena (pos.val + 1) :=
          ⟨hnext.nodes.trans hkept.nodes, hnext.tbl.trans hkept.tbl,
            by rw [hnext.ticks, hkept.ticks]; omega, hnext.inv⟩
        split
        · rename_i hy
          step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
          have hf : after.val = pos.val + 1 := by scalar_tac
          have ht : id = target := by
            have he := decide_eq_true_eq.mp (hsame.symm.trans hy)
            scalar_tac
          have hh : original.vertices.val[pos.val]? = some target := by
            rw [← hv, List.getElem?_eq_getElem hi, ← hid, ht]
          exact ⟨hv, hp, hs, pos.val + 1, hkeep, hh, hv ▸ hmiss, hf, by omega, hf.symm⟩
        · rename_i hy
          step with Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
          have hf : after.val = pos.val + 1 := by scalar_tac
          have ht : id ≠ target := by
            rintro rfl
            exact hy (by simp [hsame])
          have hm : target ∉ state.vertices.val.take after.val := by
            rw [hf, List.take_succ_eq_append_getElem hi, ← hid, List.mem_append]
            exact not_or.mpr ⟨hmiss, fun hmem => ht (List.mem_singleton.mp hmem).symm⟩
          have hw : after.val ≤ state.vertices.val.length := by omega
          have hlim : after.val ≤ limit.val := by omega
          refine ⟨⟨hv, hp, hs, hw, hlim, hm, hf.symm ▸ hkeep⟩, ?_⟩
          rw [← hv]
          omega
    · have he : pos.val = state.vertices.val.length := by scalar_tac
      have hm : target ∉ original.vertices.val := by
        simpa only [he, hv, List.take_length] using hmiss
      exact (WP.spec_ok _).mpr ⟨hv, hp, hs, pos.val, hkept, hm, hv ▸ he, hlimit, rfl⟩
  · exact hstate

private theorem SessionAt.kept {P : Program} {q : Rel} {session next : Session} {terms : List GTerm}
    {cost : Nat} (h : SessionAt nm P q session terms) (hk : Kept session.arena next.arena cost)
    (hv : next.vertices = session.vertices) (hp : next.path = session.path)
    (hs : next.suffix = session.suffix) :
    SessionAt nm P q next terms := by
  refine ⟨hk.inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv, hk.nodes]
    exact h.vertices
  · simpa only [hp] using h.path
  · simpa only [hp, hv] using h.width
  · simpa only [hp, hs] using h.root
  · simpa only [hp, hs] using h.closed
  · simpa only [hp] using h.source

/-- Binding a local pin charges one arena identity test per visited handle.
The original nodes, carrier, and already closed path remain available afterward. -/
theorem pin_spec {P : Program} {q : Rel} {session : Session} {terms : List GTerm}
    (h : SessionAt nm P q session terms) (target : store.TermId) (limit : Usize)
    (hr : Room session.arena limit.val) :
    session.pin target limit ⦃ result next =>
      SessionAt nm P q next terms ∧ next.vertices = session.vertices ∧
      next.path = session.path ∧ next.suffix = session.suffix ∧
      ∃ cost, Kept session.arena next.arena cost ∧ PinAt session.vertices.val target limit result cost ⦄ := by
  unfold Session.pin
  have hz : (0#usize).val = 0 := by scalar_tac
  have hstate : PinLoopAt session session 0#usize target limit := by
    refine ⟨rfl, rfl, rfl, by simp, by simp, by simp, rfl, rfl, ?_, h.inv⟩
    rw [hz, Nat.add_zero]
  step with pin_loop_spec session session target limit 0#usize hr hstate
    as ⟨result, arena, vertices, path, suffix, hv, hp, hs, cost, hkeep, hpin⟩
  exact ⟨h.kept hkeep hv hp hs, hv, hp, hs, cost, hkeep, hpin⟩

theorem into_arena_spec (session : Session) :
    session.into_arena ⦃ arena => arena = session.arena ⦄ :=
  (WP.spec_ok _).mpr rfl

end RwLogVerified.SeparatorSession
