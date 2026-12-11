import RwLogVerified.UnionFactor
import RwLogVerified.SearchTrace
import RwLogVerified.SearchInspect

/-!
# Live migration of a duplicate union

The equality check changes only the selected query. The memo remains valid
for the same definitions, and the subscriber's pending round keeps its
existing answer handles and delivery obligation.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.SearchMigration

open RwLogVerified.RevisionReuse (CompareAt comparisonCost kept_refl same_expr_spec exprAt_unique)
open RwLogVerified.GradeBuckets (exprNodes)
open rwlog_core.search.migration

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure SameQuery (P : Program) (original current : Rel) : Prop where
  source : P.pairs original = P.pairs current
  pairs : ∀ depth, Answer.pairs P.sorts.interp (Naive.round P depth original).1 =
    Answer.pairs P.sorts.interp (Naive.round P depth current).1
  closes : ∀ depth, (Naive.round P depth original).2 = (Naive.round P depth current).2

theorem SameQuery.refl (P : Program) (q : Rel) : SameQuery P q q :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem SameQuery.trans {P : Program} {q r target : Rel} (h : SameQuery P q r)
    (h' : SameQuery P r target) : SameQuery P q target :=
  ⟨h.source.trans h'.source, fun depth => (h.pairs depth).trans (h'.pairs depth),
    fun depth => (h.closes depth).trans (h'.closes depth)⟩

/-- Removing a duplicate union operand preserves answers and closing decisions
at every reference depth, in addition to the complete source relation. -/
theorem duplicate_union (P : Program) (q : Rel) : SameQuery P (.or q q) q := by
  constructor
  · change denoteAt _ _ (.or q q) = denoteAt _ _ q
    rw [denoteAt, Set.union_self]
  · intro depth
    rw [Naive.round]
    ext pair
    simp only [Answer.pairs, Set.mem_iUnion, List.mem_append, or_self]
  · intro depth
    rw [Naive.round]
    exact Bool.and_self _

structure KeptCursor (before after : search.Search) (cap : Usize) : Prop where
  definitions : after.unfolding.definitions = before.unfolding.definitions
  memo : after.unfolding.memo = before.unfolding.memo
  depth : after.depth = before.depth
  flags : after.flags = before.flags
  arena : ∃ ticks ≤ 3 * cap.val, Kept before.unfolding.arena after.unfolding.arena ticks

private theorem KeptCursor.nodes {before after : search.Search} {cap : Usize}
    (h : KeptCursor before after cap) : after.unfolding.arena.nodes.val = before.unfolding.arena.nodes.val := by
  obtain ⟨_, _, hk⟩ := h.arena
  exact hk.nodes

private theorem readout_same_nodes {before after : store.Store}
    (h : after.nodes.val = before.nodes.val) (answers : eval.Answers) (M : Interp) :
    rustAnswerPairs nm after M answers = rustAnswerPairs nm before M answers := by
  ext pair
  constructor
  · rintro ⟨spans, hs, hp⟩
    exact ⟨spans, hs.extends (Extends.of_eq h.symm), hp⟩
  · rintro ⟨spans, hs, hp⟩
    exact ⟨spans, hs.extends (Extends.of_eq h), hp⟩

theorem KeptCursor.readout {before after : search.Search} {cap : Usize}
    (h : KeptCursor before after cap) (answers : eval.Answers) (M : Interp) :
    rustAnswerPairs nm after.unfolding.arena M answers =
      rustAnswerPairs nm before.unfolding.arena M answers :=
  readout_same_nodes h.nodes answers M

private def CompareResult (left right : eval.Expr) (cap : Usize) : Migration → Prop
  | .Merged checked =>
      checked.val = exprNodes left + exprNodes right ∧ checked.val ≤ cap.val ∧ left = right
  | .Distinct checked =>
      checked.val = exprNodes left + exprNodes right ∧ checked.val ≤ cap.val ∧ left ≠ right
  | .WorkLimit => cap.val < exprNodes left + exprNodes right
  | .Unsupported => False

private structure ComparisonAt (before after : eval.Unfolding) (cap : Usize) : Prop where
  definitions : after.definitions = before.definitions
  memo : after.memo = before.memo
  arena : ∃ ticks ≤ 3 * cap.val, Kept before.arena after.arena ticks

private theorem same_query_spec (before : eval.Unfolding) (left right : eval.Expr)
    (hi : Inv before.arena) (hr : Room before.arena (comparisonCost left)) :
    before.same_query left right ⦃ bit after => after.definitions = before.definitions ∧
      after.memo = before.memo ∧ CompareAt before.arena after.arena (comparisonCost left) bit (left = right) ⦄ := by
  unfold eval.Unfolding.same_query
  step with same_expr_spec before.arena left right hi hr as ⟨bit, after, hf⟩
  exact hf

private theorem compare_spec (before : eval.Unfolding) (left right : eval.Expr) (cap : Usize)
    (hi : Inv before.arena) (hr : Room before.arena (3 * cap.val)) :
    search.migration.compare before left right cap ⦃ outcome after =>
      ComparisonAt before after cap ∧ CompareResult left right cap outcome ⦄ := by
  have hsame : ComparisonAt before before cap :=
    ⟨rfl, rfl, 0, Nat.zero_le _, kept_refl _ hi⟩
  unfold search.migration.compare
  step with UnionFactor.count_nodes_spec left cap as ⟨leftCount, hl⟩
  cases leftCount with
  | none =>
    have hleft : cap.val < exprNodes left := hl
    exact (WP.spec_ok _).mpr ⟨hsame, (hleft.trans_le (Nat.le_add_right _ _))⟩
  | some leftCount =>
    obtain ⟨hleft, hcap⟩ := hl
    step with Usize.sub_spec (x := cap) (y := leftCount) hcap as ⟨remaining, hremaining⟩
    step with UnionFactor.count_nodes_spec right remaining as ⟨rightCount, hright⟩
    cases rightCount with
    | none =>
      have hh : remaining.val < exprNodes right := hright
      have hremain : remaining.val = cap.val - leftCount.val := hremaining
      exact (WP.spec_ok _).mpr ⟨hsame, by dsimp only [CompareResult]; omega⟩
    | some rightCount =>
      obtain ⟨hright, hrightCap⟩ := hright
      have hremain : remaining.val = cap.val - leftCount.val := hremaining
      have hsum : leftCount.val + rightCount.val ≤ cap.val := by omega
      have hmax : cap.val ≤ Usize.max := by scalar_tac
      step with Usize.add_spec (x := leftCount) (y := rightCount) (hsum.trans hmax)
        as ⟨checked, hchecked⟩
      have hc : checked.val = exprNodes left + exprNodes right := hchecked.trans (by omega)
      have hbound : checked.val ≤ cap.val := hchecked.trans_le hsum
      have hcompare : comparisonCost left ≤ 3 * cap.val :=
        (UnionFactor.comparisonCost_le left).trans (Nat.mul_le_mul_left _ (hleft ▸ hcap))
      step with same_query_spec before left right hi (hr.mono hcompare) as ⟨bit, after, hdefs, hmemo, he⟩
      obtain ⟨he, spent, hs, hk⟩ := he
      have happ : ComparisonAt before after cap := ⟨hdefs, hmemo, spent, hs.trans hcompare, hk⟩
      split
      · rename_i hy
        exact (WP.spec_ok _).mpr ⟨happ, hc, hbound, he.mp hy⟩
      · rename_i hn
        exact (WP.spec_ok _).mpr ⟨happ, hc, hbound, fun x => hn (he.mpr x)⟩

private def RewriteResult (before after : eval.Expr) (cap : Usize) : Migration → Prop
  | .Merged checked =>
      ∃ left, before = .Or left left ∧ after = left ∧ checked.val = exprNodes left + exprNodes left ∧
        checked.val ≤ cap.val
  | .Distinct checked =>
      after = before ∧ ∃ left right, before = .Or left right ∧
        checked.val = exprNodes left + exprNodes right ∧ checked.val ≤ cap.val ∧ left ≠ right
  | .WorkLimit | .Unsupported => after = before

private theorem rewrite_spec (before : search.Search) (cap : Usize)
    (hi : Inv before.unfolding.arena) (hr : Room before.unfolding.arena (3 * cap.val)) :
    rewrite before cap ⦃ outcome after => KeptCursor before after cap ∧
      RewriteResult before.query after.query cap outcome ⦄ := by
  obtain ⟨unfolding, query, depth, flags⟩ := before
  unfold rewrite
  dsimp only
  have hk : ∃ ticks ≤ 3 * cap.val, Kept unfolding.arena unfolding.arena ticks :=
    ⟨0, Nat.zero_le _, kept_refl _ hi⟩
  cases query
  case Or left right =>
    step with compare_spec unfolding left right cap hi hr as ⟨outcome, after, hkeep, ho⟩
    cases outcome with
    | Merged checked =>
      simp only [bind_ok, ↓reduceIte]
      obtain ⟨hsize, hcap, rfl⟩ := ho
      exact (WP.spec_ok _).mpr ⟨⟨hkeep.definitions, hkeep.memo, rfl, rfl, hkeep.arena⟩,
        left, rfl, rfl, hsize, hcap⟩
    | Distinct checked =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hsize, hcap, hne⟩ := ho
      exact (WP.spec_ok _).mpr ⟨⟨hkeep.definitions, hkeep.memo, rfl, rfl, hkeep.arena⟩,
        rfl, left, right, rfl, hsize, hcap, hne⟩
    | WorkLimit =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨⟨hkeep.definitions, hkeep.memo, rfl, rfl, hkeep.arena⟩, rfl⟩
    | Unsupported => exact ho.elim
  all_goals exact (WP.spec_ok _).mpr ⟨⟨rfl, rfl, rfl, rfl, hk⟩, rfl⟩


private theorem KeptCursor.search_at {P : Program} {q : Rel} {before after : search.Search}
    {cap : Usize} (h : KeptCursor before after cap) (beforeAt : SearchAt nm names P q before)
    {live : Rel} (hq : ExprAt nm names before.unfolding.arena after.query live) :
    SearchAt nm names P live after := by
  obtain ⟨_, _, hk⟩ := h.arena
  have he := Extends.of_eq hk.nodes
  refine ⟨⟨hk.inv, ?_, ?_⟩, hq.extends he, ?_, ?_⟩
  · rw [h.definitions]
    exact beforeAt.unfolding.definitions.extends he
  · rw [h.memo]
    exact beforeAt.unfolding.memo.extends he
  · rw [h.flags]
    exact beforeAt.flagsUpper
  · rw [h.definitions, h.flags]
    exact beforeAt.flagsLength

def SwitchSource (before after : Rel) : Migration → Prop
  | .Merged _ => before = .or after after
  | .Distinct _ | .WorkLimit | .Unsupported => after = before

private theorem source_switch {P : Program} {before after : search.Search} {q : Rel}
    {cap : Usize} (h : KeptCursor before after cap) (hs : SearchAt nm names P q before)
    (outcome : Migration) (hr : RewriteResult before.query after.query cap outcome) :
    ∃ live, SearchAt nm names P live after ∧ SameQuery P q live ∧ SwitchSource q live outcome := by
  cases outcome with
  | Merged checked =>
    obtain ⟨left, hquery, hout, _, _⟩ := hr
    have hsource := hs.query
    rw [hquery] at hsource
    cases hsource with
    | or a b =>
      cases exprAt_unique a b
      exact ⟨_, h.search_at hs (hout.symm ▸ a), duplicate_union P _, rfl⟩
  | Distinct _ | WorkLimit | Unsupported =>
    have he : after.query = before.query := by first | exact hr | exact hr.1
    exact ⟨q, h.search_at hs (he.symm ▸ hs.query), SameQuery.refl P q, rfl⟩

def Packet.pairs (nm : Option Nat → Sym) (P : Program) (arena : store.Store) (packet : Packet) : PRel :=
  rustAnswerPairs nm arena P.sorts.interp packet.answers

def PendingAt (nm : Option Nat → Sym) (P : Program) (original : Rel) (subscriber : Subscriber) : Prop :=
  match subscriber.pending with
  | none => True
  | some packet => packet.depth.val + 1 = subscriber.cursor.depth.val ∧
      Packet.pairs nm P subscriber.cursor.unfolding.arena packet =
        Answer.pairs P.sorts.interp (Naive.round P packet.depth.val original).1

structure SubscriberAt (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (original current : Rel) (subscriber : Subscriber) : Prop where
  search : SearchAt nm names P current subscriber.cursor
  same : SameQuery P original current
  pending : PendingAt nm P original subscriber

theorem new_spec {P : Program} {q : Rel} (cursor : search.Search)
    (h : SearchAt nm names P q cursor) :
    Subscriber.new cursor ⦃ subscriber => SubscriberAt nm names P q q subscriber ∧
      subscriber.cursor = cursor ∧ subscriber.pending = none ⦄ :=
  (WP.spec_ok _).mpr ⟨⟨h, SameQuery.refl P q, trivial⟩, rfl, rfl⟩

/-- The extracted migration transfers the pending subscriber obligation,
keeps the exact memo and continuation, and only accepts equivalent source. -/
theorem migrate_spec {P : Program} {original current : Rel} (before : Subscriber) (cap : Usize)
    (h : SubscriberAt nm names P original current before)
    (hr : Room before.cursor.unfolding.arena (3 * cap.val)) :
    before.migrate cap ⦃ outcome after =>
      KeptCursor before.cursor after.cursor cap ∧ after.pending = before.pending ∧
      ∃ live, SubscriberAt nm names P original live after ∧ SwitchSource current live outcome ⦄ := by
  unfold Subscriber.migrate
  step with rewrite_spec before.cursor cap h.search.unfolding.arena hr as ⟨outcome, cursor, hkeep, hraw⟩
  obtain ⟨live, hstate, hsame, hchanged⟩ := source_switch hkeep h.search outcome hraw
  have hp : PendingAt nm P original { before with cursor } := by
    cases hc : before.pending with
    | none => trivial
    | some packet =>
      have hbefore : packet.depth.val + 1 = before.cursor.depth.val ∧
          Packet.pairs nm P before.cursor.unfolding.arena packet =
            Answer.pairs P.sorts.interp (Naive.round P packet.depth.val original).1 := by
        simpa only [PendingAt, hc] using h.pending
      exact ⟨hkeep.depth.symm ▸ hbefore.1,
        (hkeep.readout packet.answers P.sorts.interp).trans hbefore.2⟩
  exact ⟨hkeep, live, ⟨hstate, h.same.trans hsame, hp⟩, hchanged⟩

/-- Deliver at most the recorded packet. The resulting slot is empty, and
neither the query nor its next round is advanced through this read. -/
theorem take_spec {P : Program} {original current : Rel} (before : Subscriber)
    (h : SubscriberAt nm names P original current before) :
    before.take ⦃ packet after => packet = before.pending ∧ after.pending = none ∧
      after.cursor = before.cursor ∧ SubscriberAt nm names P original current after ⦄ :=
  (WP.spec_ok _).mpr ⟨rfl, rfl, rfl, h.search, h.same, trivial⟩

theorem take_twice_spec (before : Subscriber) :
    (do
      let (first, middle) ← before.take
      let (second, after) ← middle.take
      ok (first, second, after)) ⦃ first second after =>
        first = before.pending ∧ second = none ∧ after.cursor = before.cursor ∧ after.pending = none ⦄ := by
  have takeRaw (state : Subscriber) : state.take ⦃ packet after =>
      packet = state.pending ∧ after = { state with pending := none } ⦄ :=
    (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  step with takeRaw before as ⟨first, middle, hfirst, hm⟩
  step with takeRaw middle as ⟨second, after, hsecond, ha⟩
  refine ⟨hfirst, ?_, ?_, ?_⟩
  · rw [hsecond, hm]
  · rw [ha, hm]
  · rw [ha]

def ServicePost (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (original current : Rel) (before : Subscriber) : Service → Prop
  | .Backpressure after => after = before ∧ before.pending.isSome = true
  | .Open after =>
    before.pending = none ∧ SubscriberAt nm names P original current after ∧
      after.cursor.depth.val = before.cursor.depth.val + 1 ∧
      (Naive.round P before.cursor.depth.val original).2 = false ∧
      ∃ packet, after.pending = some packet ∧ packet.depth = before.cursor.depth
  | .Complete depth answers unfolding =>
    before.pending = none ∧ depth = before.cursor.depth ∧ UnfoldingAt nm names P unfolding ∧
      rustAnswerPairs nm unfolding.arena P.sorts.interp answers = P.pairs original
  | .DepthLimit depth answers unfolding =>
    before.pending = none ∧ depth = before.cursor.depth ∧ depth.val = Usize.max ∧
      UnfoldingAt nm names P unfolding ∧ (Naive.round P depth.val original).2 = false ∧
      rustAnswerPairs nm unfolding.arena P.sorts.interp answers =
        Answer.pairs P.sorts.interp (Naive.round P depth.val original).1

/-- Once the subscriber reads its pending round, one service call executes
the next required round at the unchanged source depth. -/
theorem service_spec {P : Program} {original current : Rel} (before : Subscriber)
    (h : SubscriberAt nm names P original current before) (hnm : Function.Injective nm)
    (hnames : Function.Injective names)
    (hr : Room before.cursor.unfolding.arena (roundBudget (nm none) P before.cursor.depth.val current)) :
    before.service ⦃ result => ServicePost nm names P original current before result ⦄ := by
  unfold Subscriber.service
  cases hp : before.pending with
  | some packet =>
    exact (WP.spec_ok _).mpr ⟨rfl, by simp [hp]⟩
  | none =>
    step with search_advance_spec hnm hnames before.cursor P current h.search hr as ⟨event, he⟩
    have hround := he.pairs_eq.trans (h.same.pairs before.cursor.depth.val).symm
    have hOpen (hne : ¬ event.isComplete) : (Naive.round P before.cursor.depth.val original).2 = false := by
      rw [h.same.closes]
      cases hc : (Naive.round P before.cursor.depth.val current).2
      · rfl
      · exact (hne (he.closes hc)).elim
    cases event with
    | Emitted depth answers next =>
      have hn := he.next_status (show (search.SearchStep.Emitted depth answers next).next = some next from rfl)
      have hdepth : depth = before.cursor.depth := he.depth
      have hnew : SubscriberAt nm names P original current
          ⟨next, some ⟨depth, answers⟩⟩ := by
        refine ⟨hn.1, h.same, ?_⟩
        change depth.val + 1 = next.depth.val ∧
          rustAnswerPairs nm next.unfolding.arena P.sorts.interp answers =
            Answer.pairs P.sorts.interp (Naive.round P depth.val original).1
        rw [hdepth]
        exact ⟨hn.2.2.2.1.symm, hround⟩
      exact (WP.spec_ok _).mpr ⟨hp, hnew, hn.2.2.2.1, hOpen (fun h => h), _, rfl, hdepth⟩
    | Complete depth answers unfolding =>
      exact (WP.spec_ok _).mpr ⟨hp, he.depth, he.unfolding,
        (he.final_eq trivial).trans h.same.source.symm⟩
    | DepthLimit depth answers unfolding =>
      have hdepth : depth = before.cursor.depth := he.depth
      exact (WP.spec_ok _).mpr ⟨hp, hdepth, hdepth.symm ▸ he.status, he.unfolding,
        hdepth.symm ▸ hOpen (fun h => h), hdepth.symm ▸ hround⟩

/-- A closing reference round completes the migrated subscriber when its
pending obligation has been read. -/
theorem service_closing {P : Program} {original current : Rel} (before : Subscriber)
    (h : SubscriberAt nm names P original current before) (hnm : Function.Injective nm)
    (hnames : Function.Injective names)
    (hr : Room before.cursor.unfolding.arena (roundBudget (nm none) P before.cursor.depth.val current))
    (hp : before.pending = none) (hc : (Naive.round P before.cursor.depth.val original).2 = true) :
    before.service ⦃ result => ∃ depth answers unfolding, result = .Complete depth answers unfolding ∧
      rustAnswerPairs nm unfolding.arena P.sorts.interp answers = P.pairs original ⦄ := by
  apply WP.spec_mono (service_spec before h hnm hnames hr)
  intro result hresult
  cases result with
  | Backpressure after => exact (by simpa [hp] using hresult.2)
  | Open after => exact (Bool.false_ne_true (hresult.2.2.2.1.symm.trans hc)).elim
  | Complete depth answers unfolding => exact ⟨depth, answers, unfolding, rfl, hresult.2.2.2⟩
  | DepthLimit depth answers unfolding =>
    exact (Bool.false_ne_true (hresult.2.2.2.2.1.symm.trans (hresult.2.1.symm ▸ hc))).elim


/-- Terms in a retained or delivered packet can be inspected through its
current subscriber without advancing the pending obligation. -/
theorem inspect_spec {P : Program} {original current : Rel} (before : Subscriber)
    (handle : store.TermId) (h : SubscriberAt nm names P original current before)
    (hr : Room before.cursor.unfolding.arena 1) :
    before.inspect handle ⦃ node after =>
      node = before.cursor.unfolding.arena.nodes.val[handle.val]? ∧
      SubscriberAt nm names P original current after ∧ after.pending = before.pending ∧
      after.cursor.depth = before.cursor.depth ∧
      after.cursor.unfolding.arena.nodes.val = before.cursor.unfolding.arena.nodes.val ⦄ := by
  unfold Subscriber.inspect
  step with search_inspect_spec before.cursor handle h.search hr
    as ⟨node, cursor, hnode, hstate, hdepth, _, _, _, hn, _⟩
  have hpending : PendingAt nm P original { before with cursor } := by
    cases hp : before.pending with
    | none => trivial
    | some packet =>
      have hbefore : packet.depth.val + 1 = before.cursor.depth.val ∧
          Packet.pairs nm P before.cursor.unfolding.arena packet =
            Answer.pairs P.sorts.interp (Naive.round P packet.depth.val original).1 := by
        simpa only [PendingAt, hp] using h.pending
      exact ⟨hdepth.symm ▸ hbefore.1,
        (readout_same_nodes hn packet.answers P.sorts.interp).trans hbefore.2⟩
  exact ⟨hnode, ⟨hstate, h.same, hpending⟩, hdepth, hn⟩

theorem SwitchSource.roundBudget_le (nil : Sym) (P : Program) (depth : Nat)
    {current live : Rel} {migration : Migration} (h : SwitchSource current live migration) :
    roundBudget nil P depth live ≤ roundBudget nil P depth current := by
  cases migration with
  | Merged _ =>
    have he : current = .or live live := h
    rw [he, roundBudget]
    exact Nat.le_add_right _ _
  | Distinct _ | WorkLimit | Unsupported =>
    have he : live = current := h
    exact he ▸ Nat.le_refl _

/-- The live sequence transfers exactly the old pending packet, then serves
the next required source round within the old round allowance. -/
theorem migrate_take_service_spec {P : Program} {original current : Rel}
    (before : Subscriber) (cap : Usize) (h : SubscriberAt nm names P original current before)
    (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (hr : Room before.cursor.unfolding.arena
      (3 * cap.val + roundBudget (nm none) P before.cursor.depth.val current)) :
    (do
      let (migration, transferred) ← before.migrate cap
      let (packet, ready) ← transferred.take
      let result ← ready.service
      ok (migration, packet, result)) ⦃ migration packet result =>
        packet = before.pending ∧ ∃ live ready,
          KeptCursor before.cursor ready.cursor cap ∧ ready.pending = none ∧
          SwitchSource current live migration ∧ ServicePost nm names P original live ready result ⦄ := by
  step with migrate_spec before cap h (hr.mono (Nat.le_add_right _ _))
    as ⟨migration, transferred, hkeep, hpending, live, htransferred, hswitch⟩
  step with take_spec transferred htransferred as ⟨packet, ready, hpacket, hempty, hready, hstate⟩
  have hkept : KeptCursor before.cursor ready.cursor cap := hready.symm ▸ hkeep
  obtain ⟨spent, hspent, hclock⟩ := hkept.arena
  have hbound := SwitchSource.roundBudget_le (nm none) P before.cursor.depth.val hswitch
  have hroom : Room ready.cursor.unfolding.arena
      (roundBudget (nm none) P ready.cursor.depth.val live) := by
    rw [hkept.depth]
    have ht := hclock.ticks
    unfold Room at hr ⊢
    omega
  step with service_spec ready hstate hnm hnames hroom as ⟨result, hresult⟩
  exact ⟨hpacket.trans hpending, live, ready, hkept, hempty, hswitch, hresult⟩

end RwLogVerified.SearchMigration
