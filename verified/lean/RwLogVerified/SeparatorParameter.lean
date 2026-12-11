import RwLogVerified.SeparatorSession

/-!
# A carried right coordinate in finite source chains

The recognizer checks every source span before sharing its live path. The
carried variable is the right child of both endpoint applications. Both
live children are ground, and the source constraint list is empty.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SeparatorParameter

open RwLog.Optimized.Closure (groundPattern groundPattern_bind)
open RwLogVerified.FinitePlan (GroundAt GroundMemo VerticesAt decode ground_spec
  groundPending groundPending_card_le)
open RwLogVerified.FiniteClosure (Fact Within decodeFact)
open rwlog_core.separator_source.session.parameter

variable {nm : Option Nat → Sym} {names : Nat → Name}

def carriedSpan (left right : GTerm) : Span :=
  ⟨.app (groundPattern left) (.var 0), .app (groundPattern right) (.var 0), []⟩

def liveSpan (left right : GTerm) : Span :=
  ⟨groundPattern left, groundPattern right, []⟩

inductive Separated : Rel → Rel → Prop where
  | zero : Separated .zero .zero
  | span (left right : GTerm) : Separated (.span (carriedSpan left right)) (.span (liveSpan left right))
  | or {a b x y : Rel} : Separated a x → Separated b y → Separated (.or a b) (.or x y)
  | seq {a b x y : Rel} : Separated a x → Separated b y → Separated (.seq a b) (.seq x y)

private theorem groundPattern_vars (ground : GTerm) : (groundPattern ground).vars = [] := by
  induction ground with
  | var x => exact x.elim
  | sym => rfl
  | app a b ha hb =>
    change (groundPattern a).vars ++ (groundPattern b).vars = []
    rw [ha, hb]
    rfl

theorem rejects_live_use (source : Span) (live carried : Pat)
    (hl : source.l = .app live carried) (hused : 0 ∈ live.vars) :
    ¬ ∃ residual, Separated (.span source) residual := by
  rintro ⟨_, h⟩
  cases h with
  | span left right =>
    have he : groundPattern left = live := (Term.app.inj hl).1
    rw [← he, groundPattern_vars] at hused
    exact List.not_mem_nil hused

theorem rejects_constraints (source : Span) (hconstraints : source.c ≠ []) :
    ¬ ∃ residual, Separated (.span source) residual := by
  rintro ⟨_, h⟩
  cases h
  exact hconstraints rfl

theorem rejects_choice_right (left right : Rel) (h : ¬ ∃ residual, Separated right residual) :
    ¬ ∃ residual, Separated (.or left right) residual := by
  rintro ⟨_, hchoice⟩
  cases hchoice with
  | or _ hr => exact h ⟨_, hr⟩

def atParameter (relation : PRel) (parameter : GTerm) : PRel :=
  {pair | ∃ left right, (left, right) ∈ relation ∧
    pair = (.app left parameter, .app right parameter)}

def lift (relation : PRel) : PRel := {pair | ∃ parameter, pair ∈ atParameter relation parameter}

private theorem lift_empty : lift (∅ : PRel) = ∅ := by
  ext pair
  simp [lift, atParameter]

private theorem lift_union (left right : PRel) :
    lift (left ∪ right) = lift left ∪ lift right := by
  ext pair
  simp only [lift, atParameter, Set.mem_ofPred_eq, Set.mem_union]
  aesop

private theorem lift_comp (left right : PRel) :
    lift (left.comp right) = (lift left).comp (lift right) := by
  ext ⟨start, finish⟩
  constructor
  · rintro ⟨parameter, a, c, ⟨b, ha, hb⟩, he⟩
    obtain ⟨hl, hr⟩ := Prod.mk.inj he
    exact ⟨.app b parameter, ⟨parameter, a, b, ha, Prod.ext hl rfl⟩,
      ⟨parameter, b, c, hb, Prod.ext rfl hr⟩⟩
  · rintro ⟨mid, ⟨p, a, b, ha, he₁⟩, ⟨q, c, d, hb, he₂⟩⟩
    obtain ⟨hl, hm₁⟩ := Prod.mk.inj he₁
    obtain ⟨hm₂, hr⟩ := Prod.mk.inj he₂
    obtain ⟨rfl, rfl⟩ := Term.app.inj (hm₁.symm.trans hm₂)
    exact ⟨p, a, d, ⟨b, ha, hb⟩, Prod.ext hl hr⟩

private theorem liveSpan_mem (M : Interp) (left right : GTerm) (pair : GTerm × GTerm) :
    pair ∈ (liveSpan left right).denAt M ↔ pair = (left, right) := by
  rcases pair with ⟨a, b⟩
  change (∃ σ : Nat → GTerm, a = (groundPattern left).bind σ ∧
      b = (groundPattern right).bind σ ∧ ∀ c ∈ ([] : RwLog.Store), c.bind σ ∈ M) ↔ _
  simp only [groundPattern_bind, List.not_mem_nil, false_implies, implies_true, and_true, Prod.mk.injEq]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => .sym "", h⟩⟩

private theorem carriedSpan_denote (M : Interp) (left right : GTerm) :
    (carriedSpan left right).denAt M = lift ((liveSpan left right).denAt M) := by
  ext ⟨a, b⟩
  change (∃ σ : Nat → GTerm, a = Term.app ((groundPattern left).bind σ) (σ 0) ∧
      b = Term.app ((groundPattern right).bind σ) (σ 0) ∧ ∀ c ∈ ([] : RwLog.Store), c.bind σ ∈ M) ↔
    ∃ parameter x y, (x, y) ∈ (liveSpan left right).denAt M ∧
      (a, b) = (.app x parameter, .app y parameter)
  simp only [groundPattern_bind, List.not_mem_nil, false_implies, implies_true, and_true,
    liveSpan_mem, Prod.mk.injEq]
  constructor
  · rintro ⟨σ, ha, hb⟩
    exact ⟨σ 0, left, right, ⟨rfl, rfl⟩, ha, hb⟩
  · rintro ⟨parameter, x, y, ⟨rfl, rfl⟩, ha, hb⟩
    exact ⟨fun _ => parameter, ha, hb⟩

theorem Separated.denote {source live : Rel} (h : Separated source live)
    (M : Interp) (calls : Name → PRel) : denoteAt M calls source = lift (denoteAt M calls live) := by
  induction h with
  | zero => exact lift_empty.symm
  | span left right => exact carriedSpan_denote M left right
  | or _ _ ih₁ ih₂ => simp only [denoteAt, ih₁, ih₂, lift_union]
  | seq _ _ ih₁ ih₂ => simp only [denoteAt, ih₁, ih₂, lift_comp]

theorem provided_parameter (relation : PRel) (parameter : GTerm) :
    atParameter relation parameter =
      {pair | pair ∈ lift relation ∧
        ∃ a b : GTerm, pair = (.app a parameter, .app b parameter)} := by
  ext pair
  constructor
  · rintro ⟨a, b, hr, he⟩
    exact ⟨⟨parameter, a, b, hr, he⟩, a, b, he⟩
  · rintro ⟨⟨other, a, b, hr, he⟩, c, d, ht⟩
    have hk := (Prod.mk.inj (he.symm.trans ht)).1
    have hp := (Term.app.inj hk).2
    exact ⟨a, b, hr, hp ▸ he⟩

private theorem Separated.readSlots {source live : Rel} (h : Separated source live) :
    FinitePlan.readFactsSlots live = FinitePlan.readFactsSlots source := by
  induction h with
  | zero | span | seq => rfl
  | or _ _ ia ib => simp only [FinitePlan.readFactsSlots, ia, ib]

private theorem Separated.readBudget {source live : Rel} (h : Separated source live) (nodes : Nat) :
    SeparatorSource.readBudget nodes live = SeparatorSource.readBudget nodes source := by
  induction h with
  | zero | span => rfl
  | or ha hb =>
    simp only [SeparatorSource.readBudget, FinitePlan.readFactsBudget,
      FinitePlan.readFactsSlots, ha.readSlots, hb.readSlots]
  | seq _ _ ia ib => simp only [SeparatorSource.readBudget, ia, ib]

def peelBudget (nodes : Nat) : Nat := 3 + 4 * nodes

def stripBudget (nodes : Nat) : Rel → Nat
  | .span _ => 1 + peelBudget nodes + peelBudget nodes
  | .or a b | .seq a b => stripBudget nodes a + stripBudget nodes b
  | _ => 0

structure ScanAt (nm : Option Nat → Sym) (arena out : store.Store) (cost : Nat) : Prop where
  inv : Inv out
  nodes : out.nodes.val = arena.nodes.val
  memo : GroundMemo nm out
  ticks : out.ticks.val ≤ arena.ticks.val + cost

private theorem ScanAt.fromKept {arena out : store.Store} {cost : Nat}
    (hm : GroundMemo nm arena) (h : Kept arena out cost) :
    ScanAt nm arena out cost := ⟨h.inv, h.nodes, hm.kept h, h.ticks.le⟩

private theorem ScanAt.trans {arena mid out : store.Store} {a b : Nat}
    (ha : ScanAt nm arena mid a) (hb : ScanAt nm mid out b) :
    ScanAt nm arena out (a + b) := by
  refine ⟨hb.inv, hb.nodes.trans ha.nodes, hb.memo, ?_⟩
  have h₁ := ha.ticks
  have h₂ := hb.ticks
  omega

private theorem ScanAt.mono {arena out : store.Store} {a b : Nat}
    (ha : ScanAt nm arena out a) (hab : a ≤ b) : ScanAt nm arena out b :=
  ⟨ha.inv, ha.nodes, ha.memo, ha.ticks.trans (Nat.add_le_add_left hab _)⟩

private theorem ScanAt.room {arena out : store.Store} {a b : Nat}
    (ha : ScanAt nm arena out a) (hr : Room arena (a + b)) : Room out b := by
  have ht := ha.ticks
  unfold Room at hr ⊢
  omega

private theorem ground_fixed_spec (arena : store.Store) (term : store.TermId) (hi : Inv arena)
    (ht : term.val < arena.nodes.val.length) (hm : GroundMemo nm arena)
    (hr : Room arena (1 + 4 * arena.nodes.val.length)) :
    finite_plan.ground arena term ⦃ bit out => ScanAt nm arena out (1 + 4 * arena.nodes.val.length) ∧
      (bit = true ↔ ∃ g, GroundAt nm out.nodes.val term.val g) ⦄ := by
  have hc := groundPending_card_le arena
  apply WP.spec_mono (ground_spec arena term hi ht hm (hr.mono (by omega)))
  rintro ⟨bit, out⟩ h
  have hcost := h.accounted
  exact ⟨⟨h.inv, h.nodes, h.memo, by omega⟩, by rw [h.nodes]; exact h.answer⟩

private theorem peel_spec (arena : store.Store) (term : store.TermId) (pattern : Pat)
    (hi : Inv arena) (ht : Repr nm arena.nodes.val term.val pattern) (hm : GroundMemo nm arena)
    (hr : Room arena (peelBudget arena.nodes.val.length)) :
    peel arena term ⦃ selected out =>
      ScanAt nm arena out (peelBudget arena.nodes.val.length) ∧
        match selected with
        | none => True
        | some live => ∃ g, GroundAt nm out.nodes.val live.val g ∧ pattern = .app (groundPattern g) (.var 0) ⦄ := by
  unfold peel
  step with read_spec arena term hi ht.lt (hr.mono (by unfold peelBudget; omega)) as ⟨node, first, hn, hk⟩
  have hfirst := ScanAt.fromKept hm hk
  have hcost : 1 ≤ peelBudget arena.nodes.val.length := by unfold peelBudget; omega
  cases node
  case App live carried =>
    have hfit : live.val < term.val ∧ carried.val < term.val := hi.shape.fits _ _ hn
    have hchild : carried.val < first.nodes.val.length := by rw [hk.nodes]; exact hfit.2.trans ht.lt
    have hroom : Room first 1 := hfirst.room (hr.mono (by unfold peelBudget; omega))
    step with read_spec first carried hk.inv hchild hroom as ⟨carriedNode, second, hcarry, hk₂⟩
    have hsecond := hfirst.trans (ScanAt.fromKept hfirst.memo hk₂)
    have hc₂ : 1 + 1 ≤ peelBudget arena.nodes.val.length := by unfold peelBudget; omega
    cases carriedNode
    case V0 =>
      simp only [bind_ok, ↓reduceIte]
      have hgroom : Room second (1 + 4 * second.nodes.val.length) := by
        rw [hsecond.nodes]
        apply hsecond.room
        unfold peelBudget at hr
        exact hr.mono (by omega)
      have hlive : live.val < second.nodes.val.length := by rw [hsecond.nodes]; exact hfit.1.trans ht.lt
      step with ground_fixed_spec second live hsecond.inv hlive hsecond.memo hgroom as ⟨yes, out, hfinal, hg⟩
      have hscan : ScanAt nm arena out (peelBudget arena.nodes.val.length) :=
        (hsecond.trans hfinal).mono (by rw [hsecond.nodes]; unfold peelBudget; omega)
      split
      · rename_i hyes
        obtain ⟨g, hground⟩ := hg.mp hyes
        have hp : Repr nm arena.nodes.val term.val (.app (groundPattern g) (.var 0)) := by
          have hlive := hground.repr
          rw [hscan.nodes] at hlive
          exact .app hn hlive (.var (.zero (hk.nodes ▸ hcarry)))
        exact (WP.spec_ok _).mpr ⟨hscan, g, hground, ht.unique hp⟩
      · exact (WP.spec_ok _).mpr ⟨hscan, trivial⟩
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).mpr ⟨hsecond.mono hc₂, trivial⟩
  all_goals exact (WP.spec_ok _).mpr ⟨hfirst.mono hcost, trivial⟩

private theorem strip_span_spec (arena : store.Store) (raw : span.Span) (source : Span)
    (hi : Inv arena) (hs : SpanAt nm arena.nodes.val raw source) (hm : GroundMemo nm arena)
    (hr : Room arena (stripBudget arena.nodes.val.length (.span source))) :
    strip_span arena raw ⦃ selected out =>
      ScanAt nm arena out (stripBudget arena.nodes.val.length (.span source)) ∧
      match selected with
      | none => True
      | some live => ∃ left right, source = carriedSpan left right ∧
        SpanAt nm out.nodes.val live (liveSpan left right) ⦄ := by
  unfold strip_span
  have hspend : 1 ≤ stripBudget arena.nodes.val.length (.span source) := by
    simp only [stripBudget]
    omega
  have hr₁ : Room arena 1 := hr.mono hspend
  step with read_spec arena raw.c hi hs.c.lt hr₁ as ⟨constraint, first, hc, hk⟩
  have hfirst := ScanAt.fromKept hm hk
  cases constraint
  case Nil =>
    simp only [bind_ok, ↓reduceIte]
    have hrL : Room first (peelBudget first.nodes.val.length) := by
      rw [hk.nodes]
      exact hfirst.room (hr.mono (by simp [stripBudget]))
    step with peel_spec first raw.l source.l hk.inv (hk.nodes.symm ▸ hs.l) hfirst.memo hrL
      as ⟨left, second, hl, hleft⟩
    have hLeft : ScanAt nm arena second (1 + peelBudget arena.nodes.val.length) :=
      hfirst.trans (hk.nodes ▸ hl)
    cases left with
    | none => exact (WP.spec_ok _).mpr ⟨hLeft.mono (by simp [stripBudget]), trivial⟩
    | some left =>
      obtain ⟨a, ha, haleft⟩ := hleft
      have hrR : Room second (peelBudget second.nodes.val.length) := by
        rw [hLeft.nodes]
        exact hLeft.room hr
      step with peel_spec second raw.r source.r hLeft.inv (hLeft.nodes.symm ▸ hs.r) hLeft.memo hrR
        as ⟨right, out, hr', hright⟩
      have hscan : ScanAt nm arena out (stripBudget arena.nodes.val.length (.span source)) :=
        hLeft.trans (hLeft.nodes ▸ hr')
      cases right with
      | none => exact (WP.spec_ok _).mpr ⟨hscan, trivial⟩
      | some right =>
        obtain ⟨b, hb, hbright⟩ := hright
        have hnil : source.c = [] := encList_of_not_app hs.c hc (by intro x y h; cases h)
        have hs' : source = carriedSpan a b := by
          cases source
          simp_all only [carriedSpan]
        exact (WP.spec_ok _).mpr ⟨hscan, a, b, hs', hr'.nodes.symm ▸ ha.repr, hb.repr,
          hscan.nodes.symm ▸ Repr.nil hc⟩
  all_goals
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact (WP.spec_ok _).mpr ⟨hfirst.mono hspend, trivial⟩


theorem strip_spec (arena : store.Store) (source : eval.Expr) (q : Rel)
    (hi : Inv arena) (he : ExprAt nm names arena source q) (hm : GroundMemo nm arena)
    (hr : Room arena (stripBudget arena.nodes.val.length q)) :
    strip arena source ⦃ selected out => ScanAt nm arena out (stripBudget arena.nodes.val.length q) ∧
      match selected with
      | none => True
      | some raw => ∃ live, ExprAt nm names out raw live ∧ Separated q live ⦄ := by
  induction source generalizing arena q with
  | Zero =>
    cases he
    rw [strip]
    exact (WP.spec_ok _).mpr ⟨⟨hi, rfl, hm, Nat.le_add_right _ _⟩, .zero, .zero, .zero⟩
  | Span raw =>
    cases he with
    | span hs =>
      rw [strip]
      step with strip_span_spec arena raw _ hi hs hm hr as ⟨value, out, hscan, hlive⟩
      cases value with
      | none => exact (WP.spec_ok _).mpr ⟨hscan, trivial⟩
      | some live =>
        obtain ⟨a, b, rfl, hab⟩ := hlive
        exact (WP.spec_ok _).mpr ⟨hscan, _, .span hab, .span a b⟩
  | And | Conv | Call =>
    cases he
    rw [strip]
    exact (WP.spec_ok _).mpr ⟨⟨hi, rfl, hm, Nat.le_add_right _ _⟩, trivial⟩
  | Or left right ihL ihR | Seq left right ihL ihR =>
    cases he
    rename_i a b hL hR
    rw [strip]
    have hrL : Room arena (stripBudget arena.nodes.val.length a) :=
      hr.mono (Nat.le_add_right _ _)
    step with ihL arena a hi hL hm hrL as ⟨first, mid, hmid, hfirst⟩
    cases first with
    | none => exact (WP.spec_ok _).mpr ⟨hmid.mono (Nat.le_add_right _ _), trivial⟩
    | some first =>
      obtain ⟨x, hx, ha⟩ := hfirst
      have hrR : Room mid (stripBudget mid.nodes.val.length b) := by
        rw [hmid.nodes]
        exact hmid.room hr
      step with ihR mid b hmid.inv (hR.extends (Extends.of_eq hmid.nodes)) hmid.memo hrR
        as ⟨second, out, hfinal, hsecond⟩
      have hscan := hmid.trans (hmid.nodes ▸ hfinal)
      cases second with
      | none => exact (WP.spec_ok _).mpr ⟨hscan, trivial⟩
      | some second =>
        obtain ⟨y, hy, hb⟩ := hsecond
        have hx' := hx.extends (Extends.of_eq hfinal.nodes)
        first
        | exact (WP.spec_ok _).mpr ⟨hscan, _, .or hx' hy, .or ha hb⟩
        | exact (WP.spec_ok _).mpr ⟨hscan, _, .seq hx' hy, .seq ha hb⟩

structure CacheAt (nm : Option Nat → Sym) (P : Program) (q : Rel) (cache : Cache)
    (terms : List GTerm) : Prop where
  inv : Inv cache.arena
  carrier : VerticesAt nm cache.arena.nodes.val cache.carrier.val terms
  facts : ∀ fact ∈ cache.facts.val, Within cache.carrier.val.length fact
  source : P.pairs q = lift {pair | ∃ fact ∈ cache.facts.val, decodeFact (decode terms) fact = pair}

def openBudget (arena : store.Store) (q : Rel) : Nat :=
  1 + stripBudget arena.nodes.val.length q + SeparatorSession.startupBudget arena q

def SourcePost (nm : Option Nat → Sym) (P : Program) (q : Rel) (arena : store.Store) :
    Start → Prop
  | .Ready cache =>
    cache.arena.nodes.val = arena.nodes.val ∧ cache.arena.ticks.val ≤ arena.ticks.val + openBudget arena q ∧
      ∃ terms, CacheAt nm P q cache terms
  | .Unsupported out =>
    Inv out ∧ out.nodes.val = arena.nodes.val ∧ out.ticks.val ≤ arena.ticks.val + openBudget arena q
  | .CapacityLimit out =>
    Inv out ∧ out.nodes.val = arena.nodes.val ∧ out.ticks.val ≤ arena.ticks.val + openBudget arena q ∧
      ∃ live, Separated q live

/-- Startup caches the exact finite live relation with its original handles.
A capacity status has already passed the whole-source independence check. -/
theorem open_spec (arena : store.Store) (P : Program) (q : Rel) (source : eval.Expr)
    (limits : separator_source.Limits) (hi : Inv arena) (he : ExprAt nm names arena source q)
    (hnm : Function.Injective nm) (hr : Room arena (openBudget arena q)) :
    Cache.open arena source limits ⦃ result => SourcePost nm P q arena result ⦄ := by
  unfold Cache.open
  have hr₁ : Room arena 1 := hr.mono (by unfold openBudget; omega)
  step with clear_spec arena .A hi hr₁ as ⟨cleared, hn, ht, hI, hm, _⟩
  have hrStrip : Room cleared (stripBudget cleared.nodes.val.length q) := by
    rw [hn]
    unfold openBudget at hr
    unfold Room at hr ⊢
    omega
  step with strip_spec cleared source q hI (he.extends (Extends.of_eq hn))
    (FinitePlan.groundMemo_empty hm) hrStrip as ⟨selected, readArena, hread, hselected⟩
  have hnodes := hread.nodes.trans hn
  have hspent : readArena.ticks.val ≤ arena.ticks.val + 1 + stripBudget arena.nodes.val.length q := by
    have hs := hread.ticks
    rw [hn] at hs
    omega
  cases selected with
  | none =>
    exact (WP.spec_ok _).mpr ⟨hread.inv, hnodes, by unfold openBudget; omega⟩
  | some raw =>
    obtain ⟨live, hlive, hseparated⟩ := hselected
    have hbudget : SeparatorSession.startupBudget readArena live = SeparatorSession.startupBudget arena q := by
      unfold SeparatorSession.startupBudget
      rw [hnodes, hseparated.readBudget]
    have hrLive : Room readArena (SeparatorSession.startupBudget readArena live) := by
      rw [hbudget]
      unfold openBudget at hr
      unfold Room at hr ⊢
      omega
    step with SeparatorSession.open_spec hnm readArena P live raw limits hread.inv hlive hrLive
      as ⟨result, hresult⟩
    have hbound (out : store.Store)
        (hs : out.ticks.val ≤ readArena.ticks.val + SeparatorSession.startupBudget readArena live) :
        out.ticks.val ≤ arena.ticks.val + openBudget arena q := by
      rw [hbudget] at hs
      unfold openBudget
      omega
    cases result with
    | Unsupported out =>
      exact (WP.spec_ok _).mpr ⟨hresult.1, hresult.2.1.trans hnodes, hbound out hresult.2.2⟩
    | CapacityLimit out =>
      exact (WP.spec_ok _).mpr ⟨hresult.1, hresult.2.1.trans hnodes, hbound out hresult.2.2,
        live, hseparated⟩
    | Ready session =>
      obtain ⟨hn, ht, terms, hstate⟩ := hresult
      step with FiniteClosure.fits_capacity_spec session.vertices.len limits.cells as ⟨fits, hf⟩
      split
      · rename_i hfits
        have hw : session.vertices.len.val = session.path.finish.val.length := by
          rw [Vec.len_val]
          exact hstate.width.symm
        have hmax : limits.cells.val ≤ Usize.max := by scalar_tac
        have harea := (hf.mp hfits).trans hmax
        step with SeparatorSource.collect_spec session.path session.vertices.len hstate.path
          (hstate.root ▸ hstate.closed) hw harea as ⟨collected, hc⟩
        cases collected with
        | none => exact hc.elim
        | some facts =>
          have hf : ∀ fact, fact ∈ facts.val ↔ SeparatorSource.Endpoint session.path fact := hc
          have hcache : CacheAt nm P q ⟨session.arena, session.vertices, facts⟩ terms := by
            refine ⟨hstate.inv, hstate.vertices, ?_, ?_⟩
            · intro fact hm
              exact hstate.width ▸ ((hf fact).mp hm).1
            · have hq : P.pairs q = lift (P.pairs live) := hseparated.denote _ _
              change P.pairs q = lift {pair | ∃ fact ∈ facts.val, decodeFact (decode terms) fact = pair}
              rw [hq, hstate.source]
              congr 1
              ext pair
              simp only [Set.mem_ofPred_eq, hf]
          exact (WP.spec_ok _).mpr ⟨hn.trans hnodes, hbound session.arena ht, terms, hcache⟩
      · exact (WP.spec_ok _).mpr ⟨hstate.inv, hn.trans hnodes, hbound session.arena ht,
          live, hseparated⟩

/-- Any expression outside the checked shape is explicitly unsupported. -/
theorem open_refuses (arena : store.Store) (q : Rel) (source : eval.Expr)
    (limits : separator_source.Limits) (hi : Inv arena) (he : ExprAt nm names arena source q)
    (hr : Room arena (openBudget arena q))
    (hbad : ¬ ∃ live, Separated q live) :
    Cache.open arena source limits ⦃ result =>
      ∃ out, result = .Unsupported out ∧ Inv out ∧ out.nodes.val = arena.nodes.val ⦄ := by
  unfold Cache.open
  have hr₁ : Room arena 1 := hr.mono (by unfold openBudget; omega)
  step with clear_spec arena .A hi hr₁ as ⟨cleared, hn, ht, hI, hm, _⟩
  have hrStrip : Room cleared (stripBudget cleared.nodes.val.length q) := by
    rw [hn]
    unfold openBudget at hr
    unfold Room at hr ⊢
    omega
  step with strip_spec cleared source q hI (he.extends (Extends.of_eq hn))
    (FinitePlan.groundMemo_empty hm) hrStrip as ⟨selected, readArena, hread, hselected⟩
  cases selected with
  | none => exact (WP.spec_ok _).mpr ⟨readArena, rfl, hread.inv, hread.nodes.trans hn⟩
  | some raw =>
    obtain ⟨live, _, hsep⟩ := hselected
    exact (hbad ⟨live, hsep⟩).elim


private def RestoredFact (carrier : List store.TermId) (parameter : store.TermId)
    (pair : Pair) (fact : Fact) : Prop :=
  carrier[fact.1.val]? = some pair.left.live ∧ carrier[fact.2.val]? = some pair.right.live ∧
    pair.left.parameter = parameter ∧ pair.right.parameter = parameter

private def RestoreAt (carrier : List store.TermId) (facts : List Fact) (parameter : store.TermId)
    (q : List Pair) (next : Nat) : Prop :=
  next ≤ facts.length ∧ List.Forall₂ (RestoredFact carrier parameter) q (facts.take next)

private theorem restore_loop_spec (carrier : Slice store.TermId) (facts : Slice Fact)
    (parameter : store.TermId) (pairs : Vec Pair) (next : Usize)
    (hwithin : ∀ fact ∈ facts.val, Within carrier.val.length fact)
    (h : RestoreAt carrier.val facts.val parameter pairs.val next.val) :
    restore_loop carrier facts parameter pairs next ⦃ result =>
      List.Forall₂ (RestoredFact carrier.val parameter) result.val facts.val ⦄ := by
  unfold restore_loop
  apply loop.spec_decr_nat (fun state : Vec Pair × Usize => facts.val.length - state.2.val)
    (fun state => RestoreAt carrier.val facts.val parameter state.1.val state.2.val)
  · rintro ⟨out, cursor⟩ ⟨hle, hdone⟩
    change cursor.val ≤ facts.val.length at hle
    change List.Forall₂ (RestoredFact carrier.val parameter) out.val (facts.val.take cursor.val) at hdone
    unfold restore_loop.body
    dsimp only
    split
    · have hi : cursor.val < facts.val.length := by scalar_tac
      have hlen : out.val.length = cursor.val := by rw [hdone.length_eq, List.length_take, Nat.min_eq_left hle]
      have hroom : out.val.length < Usize.max := hlen.symm ▸ hi.trans_le facts.length_ineq
      step with Slice.index_usize_spec facts cursor hi as ⟨fact, hf⟩
      obtain ⟨left, right⟩ := fact
      have hw := hwithin (left, right) (hf ▸ List.getElem_mem hi)
      step with Slice.index_usize_spec carrier left hw.1 as ⟨a, ha⟩
      step with Slice.index_usize_spec carrier right hw.2 as ⟨b, hb⟩
      let pair : Pair := ⟨⟨a, parameter⟩, ⟨b, parameter⟩⟩
      step with Vec.push_spec out pair hroom as ⟨emitted, hemitted⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have hafter' : after.val = cursor.val + 1 := by scalar_tac
      have htake : facts.val.take (cursor.val + 1) = facts.val.take cursor.val ++ [(left, right)] :=
        hf.symm ▸ List.take_succ_eq_append_getElem hi
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hemitted, hafter', htake]
      exact List.rel_append hdone (.cons
        ⟨ha ▸ List.getElem?_eq_getElem hw.1, hb ▸ List.getElem?_eq_getElem hw.2, rfl, rfl⟩ .nil)
    · have he : cursor.val = facts.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [he, List.take_length] using hdone)
  · exact h

private theorem restore_spec (carrier : Slice store.TermId) (facts : Slice Fact)
    (parameter : store.TermId) (hwithin : ∀ fact ∈ facts.val, Within carrier.val.length fact) :
    restore carrier facts parameter ⦃ result =>
      List.Forall₂ (RestoredFact carrier.val parameter) result.val facts.val ⦄ := by
  apply restore_loop_spec carrier facts parameter (Vec.new Pair) 0#usize hwithin
  simp [RestoreAt]

def EndpointAt (nm : Option Nat → Sym) (nodes : List store.Node)
    (endpoint : Endpoint) (ground : GTerm) : Prop :=
  ∃ live parameter, GroundAt nm nodes endpoint.live.val live ∧
    GroundAt nm nodes endpoint.parameter.val parameter ∧ ground = .app live parameter

def readout (nm : Option Nat → Sym) (arena : store.Store) (out : List Pair) : PRel :=
  {pair | ∃ row ∈ out, EndpointAt nm arena.nodes.val row.left pair.1 ∧
    EndpointAt nm arena.nodes.val row.right pair.2}

private theorem append_same_parameter {nodes : List store.Node} {carrier : List store.TermId}
    {terms : List GTerm} {parameter : store.TermId} {ground : GTerm} {row : Pair} {fact : Fact}
    (hv : VerticesAt nm nodes carrier terms) (hg : GroundAt nm nodes parameter.val ground)
    (hr : RestoredFact carrier parameter row fact) (pair : GTerm × GTerm) :
    EndpointAt nm nodes row.left pair.1 ∧ EndpointAt nm nodes row.right pair.2 ↔
      pair = (.app (decode terms fact.1) ground, .app (decode terms fact.2) ground) := by
  obtain ⟨left, hl, ha⟩ := hv.lookup hr.1
  obtain ⟨right, hr', hb⟩ := hv.lookup hr.2.1
  have hp₁ : GroundAt nm nodes row.left.parameter.val ground := hr.2.2.1.symm ▸ hg
  have hp₂ : GroundAt nm nodes row.right.parameter.val ground := hr.2.2.2.symm ▸ hg
  simp only [decode, hl, hr', Option.getD_some]
  constructor
  · rintro ⟨⟨a, p, hla, hpa, hleft⟩, ⟨b, q, hrb, hpb, hright⟩⟩
    have ea := hla.unique ha
    have eb := hrb.unique hb
    have ep := hpa.unique hp₁
    have eq := hpb.unique hp₂
    have he : pair = (.app a p, .app b q) := Prod.ext hleft hright
    simpa only [ea, eb, ep, eq] using he
  · intro h
    obtain ⟨ha', hb'⟩ := Prod.mk.inj h
    exact ⟨⟨left, ground, ha, hp₁, ha'⟩, ⟨right, ground, hb, hp₂, hb'⟩⟩

private theorem readout_exact {arena : store.Store} {carrier : List store.TermId} {terms : List GTerm}
    {parameter : store.TermId} {ground : GTerm} {out : List Pair} {facts : List Fact}
    (hv : VerticesAt nm arena.nodes.val carrier terms) (hg : GroundAt nm arena.nodes.val parameter.val ground)
    (h : List.Forall₂ (RestoredFact carrier parameter) out facts) :
    readout nm arena out = atParameter {pair | ∃ fact ∈ facts, decodeFact (decode terms) fact = pair} ground := by
  induction h with
  | nil => ext pair; simp [readout, atParameter]
  | @cons row fact out facts hrow _ ih =>
    ext pair
    have hpair := append_same_parameter hv hg hrow pair
    constructor
    · rintro ⟨next, hnext, hl, hr⟩
      rcases List.mem_cons.mp hnext with rfl | hnext
      · exact ⟨decode terms fact.1, decode terms fact.2, ⟨fact, List.mem_cons_self, rfl⟩,
          hpair.mp ⟨hl, hr⟩⟩
      · have hmem : pair ∈ readout nm arena out := ⟨next, hnext, hl, hr⟩
        rw [ih] at hmem
        obtain ⟨a, b, ⟨raw, hraw, he⟩, hp⟩ := hmem
        exact ⟨a, b, ⟨raw, List.mem_cons_of_mem _ hraw, he⟩, hp⟩
    · rintro ⟨a, b, ⟨raw, hraw, he⟩, hp⟩
      rcases List.mem_cons.mp hraw with rfl | hraw
      · change (decode terms raw.1, decode terms raw.2) = (a, b) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨row, List.mem_cons_self, hpair.mpr hp⟩
      · have hmem : pair ∈ atParameter {pair | ∃ fact ∈ facts, decodeFact (decode terms) fact = pair} ground :=
          ⟨a, b, ⟨raw, hraw, he⟩, hp⟩
        rw [← ih] at hmem
        obtain ⟨next, hnext, hn⟩ := hmem
        exact ⟨next, List.mem_cons_of_mem _ hnext, hn⟩

def parameterSlice (P : Program) (q : Rel) (ground : GTerm) : PRel :=
  {pair | pair ∈ P.pairs q ∧ ∃ left right : GTerm, pair = (.app left ground, .app right ground)}

def observeBudget (arena : store.Store) : Nat := 3 + 4 * arena.nodes.val.length

def ObservationPost (nm : Option Nat → Sym) (P : Program) (q : Rel) (before after : Cache)
    (terms : List GTerm) (parameter : store.TermId) (limit : Usize) (result : Observation) : Prop :=
  CacheAt nm P q after terms ∧
    after.carrier = before.carrier ∧ after.facts = before.facts ∧
    after.arena.nodes.val = before.arena.nodes.val ∧
    after.arena.ticks.val ≤ before.arena.ticks.val + observeBudget before.arena ∧
    match result with
    | .CapacityLimit => limit.val < before.facts.val.length
    | .InvalidParameter => ¬ ∃ ground, GroundAt nm after.arena.nodes.val parameter.val ground
    | .Complete rows =>
      rows.val.length = before.facts.val.length ∧ rows.val.length ≤ limit.val ∧
      ∃ ground, GroundAt nm after.arena.nodes.val parameter.val ground ∧
        readout nm after.arena rows.val = parameterSlice P q ground

private theorem CacheAt.sameArenaNodes {P : Program} {q : Rel} {before : Cache} {terms : List GTerm}
    (h : CacheAt nm P q before terms) (arena : store.Store) (hi : Inv arena)
    (hn : arena.nodes.val = before.arena.nodes.val) :
    CacheAt nm P q { before with arena } terms := by
  refine ⟨hi, ?_, h.facts, h.source⟩
  change VerticesAt nm arena.nodes.val before.carrier.val terms
  rw [hn]
  exact h.carrier

private theorem inspect_spec (arena : store.Store) (id : store.TermId)
    (hi : Inv arena) (hr : Room arena 1) :
    arena.inspect id ⦃ node out => Inv out ∧ out.nodes.val = arena.nodes.val ∧
      out.ticks.val ≤ arena.ticks.val + 1 ∧
      match node with
      | none => ¬ id.val < out.nodes.val.length
      | some _ => id.val < out.nodes.val.length ⦄ := by
  unfold store.Store.inspect
  dsimp only
  split
  · have hl : id.val < arena.nodes.val.length := by scalar_tac
    step with read_spec arena id hi hl hr as ⟨_, out, _, hk⟩
    exact ⟨hk.inv, hk.nodes, hk.ticks.le, hk.nodes.symm ▸ hl⟩
  · exact (WP.spec_ok _).mpr ⟨hi, rfl, Nat.le_add_right _ _, by scalar_tac⟩

/-- Each observation reads the cached finite relation. Its endpoints denote
the exact slice of the source relation at the supplied ground parameter. -/
theorem observe_spec {P : Program} {q : Rel} {before : Cache} {terms : List GTerm}
    (h : CacheAt nm P q before terms) (parameter : store.TermId) (limit : Usize)
    (hr : Room before.arena (observeBudget before.arena)) :
    before.observe parameter limit ⦃ result after =>
      ObservationPost nm P q before after terms parameter limit result ⦄ := by
  unfold Cache.observe
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨h, rfl, rfl, rfl, Nat.le_add_right _ _, by scalar_tac⟩
  have hlimit : before.facts.val.length ≤ limit.val := by scalar_tac
  step with inspect_spec before.arena parameter h.inv (hr.mono (by unfold observeBudget; omega))
    as ⟨value, readArena, hi, hn, ht, hlive⟩
  cases value with
  | none =>
    exact (WP.spec_ok _).mpr ⟨h.sameArenaNodes readArena hi hn, rfl, rfl, hn,
      ht.trans (by unfold observeBudget; omega), fun ⟨_, hg⟩ => hlive hg.repr.lt⟩
  | some value =>
    change (do
      let cleared ← store.Store.clear readArena .A
      let (bit, out) ← finite_plan.ground cleared parameter
      if bit then
        let rows ← restore before.carrier.deref before.facts.deref parameter
        ok (Observation.Complete rows, { before with arena := out })
      else ok (Observation.InvalidParameter, { before with arena := out })) ⦃ result after =>
        ObservationPost nm P q before after terms parameter limit result ⦄
    have h1 : Room readArena 1 := by
      unfold observeBudget at hr
      unfold Room at hr ⊢
      omega
    step with clear_spec readArena .A hi h1 as ⟨cleared, hc, hs, hI, hm, _⟩
    have hnodes := hc.trans hn
    have hroom : Room cleared (1 + 4 * cleared.nodes.val.length) := by
      rw [hnodes]
      unfold observeBudget at hr
      unfold Room at hr ⊢
      omega
    step with ground_fixed_spec (nm := nm) cleared parameter hI (hc.symm ▸ hlive) (FinitePlan.groundMemo_empty hm) hroom
      as ⟨yes, out, hground, he's⟩
    have hnodes' := hground.nodes.trans hnodes
    have hcost : out.ticks.val ≤ before.arena.ticks.val + observeBudget before.arena := by
      have hticks := hground.ticks
      rw [hnodes] at hticks
      unfold observeBudget
      omega
    have hstate := h.sameArenaNodes out hground.inv hnodes'
    split
    · rename_i hy
      obtain ⟨g, hg⟩ := he's.mp hy
      step with restore_spec before.carrier.deref before.facts.deref parameter
        (by simpa only [Vec.deref, Slice.from_val] using h.facts) as ⟨rows, hrestored⟩
      have hrest : List.Forall₂ (RestoredFact before.carrier.val parameter) rows.val before.facts.val := by
        simpa only [Vec.deref, Slice.from_val] using hrestored
      have hreport := readout_exact hstate.carrier hg hrest
      refine ⟨hstate, rfl, rfl, hnodes', hcost, hrest.length_eq,
        hrest.length_eq.trans_le hlimit, g, hg, hreport.trans ?_⟩
      unfold parameterSlice
      rw [h.source]
      exact provided_parameter _ _
    · rename_i hy
      exact (WP.spec_ok _).mpr ⟨hstate, rfl, rfl, hnodes', hcost, fun hg => hy (he's.mpr hg)⟩

/-- Both caller parameters observe the same checked live relation and its
original handles, while the result restores each parameter separately. -/
theorem observe_twice_spec {P : Program} {q : Rel} {before : Cache} {terms : List GTerm}
    (h : CacheAt nm P q before terms) (first second : store.TermId) (limit : Usize)
    (hr : Room before.arena (observeBudget before.arena + observeBudget before.arena)) :
    (do
      let (a, mid) ← before.observe first limit
      let (b, out) ← mid.observe second limit
      ok (a, b, out)) ⦃ a b out =>
        ∃ mid, ObservationPost nm P q before mid terms first limit a ∧
          ObservationPost nm P q mid out terms second limit b ∧
          out.carrier = before.carrier ∧ out.facts = before.facts ⦄ := by
  step with observe_spec h first limit (hr.mono (Nat.le_add_right _ _)) as ⟨a, mid, ha⟩
  have hroom : Room mid.arena (observeBudget mid.arena) := by
    have hn := ha.2.2.2.1
    have ht := ha.2.2.2.2.1
    unfold observeBudget at hr ht ⊢
    rw [hn]
    unfold Room at hr ⊢
    omega
  step with observe_spec ha.1 second limit hroom as ⟨b, out, hb⟩
  exact ⟨mid, ha, hb, hb.2.1.trans ha.2.1, hb.2.2.1.trans ha.2.2.1⟩

theorem into_arena_spec (cache : Cache) : cache.into_arena ⦃ arena => arena = cache.arena ⦄ :=
  (WP.spec_ok _).mpr rfl

end RwLogVerified.SeparatorParameter
