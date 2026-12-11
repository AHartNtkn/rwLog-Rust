import RwLogVerified.Portfolio
import RwLogVerified.SearchFork
import RwLogVerified.SearchWord
import RwLogVerified.SearchAlias
import RwLogVerified.SearchPreimage
import RwLogVerified.SearchRegistry

/-!
# Refinement of required native search service

The scheduler retains the native search cursor while speculative syntax work
advances one constructor. The preview only reports exact syntax inventory.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.RequiredSchedule

open rwlog_core RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure Inventory where
  calls : List Usize
  sequencing : Bool
  conjunction : Bool

def Inventory.empty : Inventory :=
  ⟨[], false, false⟩

def Inventory.append (a b : Inventory) : Inventory :=
  ⟨a.calls ++ b.calls, a.sequencing || b.sequencing, a.conjunction || b.conjunction⟩

def queryInventory : eval.Expr → Inventory
  | .Zero | .Span _ => .empty
  | .Call index => ⟨[index], false, false⟩
  | .Conv inner => queryInventory inner
  | .Or a b => (queryInventory a).append (queryInventory b)
  | .Seq a b => { (queryInventory a).append (queryInventory b) with sequencing := true }
  | .And a b => { (queryInventory a).append (queryInventory b) with conjunction := true }

def agendaInventory : required_schedule.Agenda → Inventory
  | .Empty => .empty
  | .Entry q rest => (queryInventory q).append (agendaInventory rest)

def callIds : required_schedule.Calls → List Usize
  | .Empty => []
  | .Entry id tail => id :: callIds tail

def seenInventory (seen : required_schedule.Inventory) : Inventory :=
  ⟨(callIds seen.calls).reverse, seen.contains_sequence, seen.contains_conjunction⟩

def previewInventory (preview : required_schedule.Preview) : Inventory :=
  (seenInventory preview.inventory).append (agendaInventory preview.pending)

theorem preview_tick_spec (preview : required_schedule.Preview) :
    required_schedule.preview_tick preview ⦃ out =>
      previewInventory out = previewInventory preview ∧ out.mode = preview.mode ⦄ := by
  rcases preview with ⟨pending, observed, mode⟩
  cases mode with
  | Paused =>
    rw [required_schedule.preview_tick]
    simp [WP.spec_ok]
  | Run =>
    cases pending with
    | Empty =>
      rw [required_schedule.preview_tick]
      simp [WP.spec_ok]
    | Entry node rest =>
      cases node <;>
        simp [required_schedule.preview_tick, WP.spec_ok,
          previewInventory, seenInventory, Inventory.append, Inventory.empty, agendaInventory,
          callIds, queryInventory, List.append_assoc, Bool.or_assoc]

/-- Count only the syntax constructors that remain to be previewed. -/
def pendingExprNodes : eval.Expr → Nat
  | .Zero | .Span _ | .Call _ => 1
  | .Conv expr => pendingExprNodes expr + 1
  | .Or a b | .Seq a b | .And a b => pendingExprNodes a + pendingExprNodes b + 1

def pendingNodes : required_schedule.Agenda → Nat
  | .Empty => 0
  | .Entry expr rest => pendingExprNodes expr + pendingNodes rest

theorem preview_does_one (preview : required_schedule.Preview) :
    required_schedule.preview_tick preview ⦃ out =>
      match preview.mode, preview.pending with
      | .Run, .Entry .. => pendingNodes out.pending + 1 = pendingNodes preview.pending
      | _, _ => out = preview ⦄ := by
  rcases preview with ⟨pending, observed, mode⟩
  cases mode with
  | Paused => simp [required_schedule.preview_tick, WP.spec_ok]
  | Run =>
    cases pending with
    | Empty => simp [required_schedule.preview_tick, WP.spec_ok]
    | Entry expr rest =>
      cases expr <;> simp [required_schedule.preview_tick, WP.spec_ok, pendingNodes,
        pendingExprNodes, Nat.add_assoc, Nat.add_comm]

/-- The preview's private agenda accounts for the entire immutable query. -/
structure ScheduledAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (state : required_schedule.ScheduledSearch) : Prop where
  required : SearchAt nm names P q state.required
  preview : previewInventory state.preview = queryInventory state.required.query

theorem inventory_spec (state : required_schedule.ScheduledSearch) :
    required_schedule.ScheduledSearch.inventory state ⦃ out =>
      match out with
      | none => state.preview.pending ≠ .Empty
      | some result => state.preview.pending = .Empty ∧
          seenInventory result = previewInventory state.preview ⦄ := by
  rw [required_schedule.ScheduledSearch.inventory]
  cases hp : state.preview.pending with
  | Empty => simp [hp, WP.spec_ok, previewInventory, agendaInventory, Inventory.append, Inventory.empty]
  | Entry node rest => simp [WP.spec_ok]

theorem ready_inventory_spec {P : Program} {q : Rel} (state : required_schedule.ScheduledSearch)
    (h : ScheduledAt nm names P q state) :
    required_schedule.ScheduledSearch.inventory state ⦃ out =>
      match out with
      | none => state.preview.pending ≠ .Empty
      | some inventory => state.preview.pending = .Empty ∧
          seenInventory inventory = queryInventory state.required.query ⦄ := by
  refine WP.spec_mono (inventory_spec state) ?_
  intro out hs
  cases out with
  | none => exact hs
  | some i => exact ⟨hs.1, hs.2.trans h.preview⟩

theorem into_search_spec (state : required_schedule.ScheduledSearch) :
    required_schedule.ScheduledSearch.into_search state ⦃ out => out = state.required ⦄ := by
  rw [required_schedule.ScheduledSearch.into_search, WP.spec_ok]

def wordView : Option required_schedule.ScheduledWord → Option optimization_plan.WordConfig
  | none => none
  | some (.TwoState symbols) => some (.TwoState symbols)
  | some (.Grammar symbols states cap) => some (.Grammar symbols states.deref cap)

def configView (config : required_schedule.ScheduledConfig) : optimization_plan.Config :=
  ⟨config.root_fuel, config.pair_capacity, config.boolean, wordView config.word⟩

private theorem scheduledConfig_advance_view (config : required_schedule.ScheduledConfig)
    (state : search.Search) (plans : Option (Slice optimization_plan.InitialPlan)) :
    required_schedule.ScheduledConfig.advance config state plans =
      (match plans with
      | none => search.Search.advance_alias state config.sorts.deref (configView config)
      | some registry => do
        let (event, _) ← state.advance_with_plans config.sorts.deref (configView config) registry
        ok event) := by
  unfold required_schedule.ScheduledConfig.advance configView
  cases hword : config.word with
  | none => cases plans <;> simp only [wordView, bind_ok]
  | some word => cases word <;> cases plans <;> simp only [wordView, bind_ok]

theorem scheduledConfig_advance_eq (config : required_schedule.ScheduledConfig)
    (state : search.Search) :
    required_schedule.ScheduledConfig.advance config state none =
      search.Search.advance_alias state config.sorts.deref (configView config) :=
  scheduledConfig_advance_view config state none

def preimageConfigView (config : required_schedule.ScheduledPreimage) : word_preimage_plan.Config :=
  ⟨config.symbols, config.transducer_rows.deref, config.output_states.deref,
    config.row_limit, config.pair_limit, config.emitted_limit⟩

theorem scheduledPreimage_advance_eq (config : required_schedule.ScheduledPreimage)
    (state : search.Search) :
    required_schedule.ScheduledPreimage.advance config state =
      search.Search.advance_preimage state (preimageConfigView config) := rfl

def policy (nil : Sym) (P : Program) (q : Rel) (initial : store.Store)
    (implementation : required_schedule.Policy) : SearchPolicy P q :=
  match implementation with
  | .Planned cap => plannedPolicy nil P q initial cap
  | .Word syms cap => wordPolicy nil P q initial syms cap
  | .Optimized config => aliasPolicy nil P q initial config.sorts.deref (configView config)
  | .Preimage config => preimagePolicy nil P q (preimageConfigView config)
  | .Registry config plans => SearchRegistry.policy nil P q initial config.sorts.deref (configView config) plans.deref

def ConfigSymbolsAt (nm : Option Nat → Sym) (P : Program) (config : required_schedule.ScheduledConfig) : Prop :=
  OptimizationPlan.BooleanAt nm P config.sorts.deref config.boolean ∧
    OptimizationPlan.WordsAt nm (wordView config.word)

def PolicySymbolsAt (nm : Option Nat → Sym) (P : Program) (implementation : required_schedule.Policy) : Prop :=
  match implementation with
  | .Planned _ => True
  | .Word syms _ => WordPlan.SymbolsAt nm syms
  | .Optimized config => ConfigSymbolsAt nm P config
  | .Preimage config => WordPlan.SymbolsAt nm config.symbols
  | .Registry config plans => ConfigSymbolsAt nm P config ∧
      ∀ plan ∈ plans.deref.val, SearchRegistry.PlanAt nm P config.sorts.deref plan

def Init.unfolding : required_schedule.Init → eval.Unfolding
  | .Ready s => s.required.unfolding
  | .Invalid u => u

def Init.isReady : required_schedule.Init → Prop
  | .Ready _ => True
  | .Invalid _ => False

theorem checked_start_spec (hnm : Function.Injective nm) (unfolding : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (implementation : required_schedule.Policy)
    (mode : required_schedule.PreviewMode)
    (hu : UnfoldingAt nm names P unfolding)
    (hd : RwLogVerified.SourceValidation.DenseProgramAt nm names unfolding.arena unfolding.definitions.deref P)
    (hq : ExprAt nm names unfolding.arena query q)
    (hr : Room unfolding.arena (RwLogVerified.SourceValidation.checkBudget P q)) :
    required_schedule.ScheduledSearch.start unfolding query implementation mode ⦃ out =>
      ValidationSnapshot nm names P q query unfolding (Init.unfolding out) ∧
      (Init.isReady out ↔ RwLog.Optimized.Validation.structural P q = true) ∧
      match out with
      | .Invalid _ => True
      | .Ready s =>
        ScheduledAt nm names P q s ∧ s.slot.val = 0 ∧ s.required.depth.val = 0 ∧
          s.policy = implementation ∧ s.preview.mode = mode ⦄ := by
  rw [required_schedule.ScheduledSearch.start]
  step with copy_expr_spec query as ⟨copy, hcopy⟩
  step with search_new_checked_spec hnm unfolding P q query hu hd hq hr as ⟨checked, hchecked⟩
  cases checked with
  | Invalid snapshot =>
    rw [WP.spec_ok]
    exact ⟨hchecked.snapshot, hchecked.ready, trivial⟩
  | Ready state =>
    rw [WP.spec_ok]
    obtain ⟨hs, hquery, hdepth⟩ := hchecked.start
    refine ⟨hchecked.snapshot, hchecked.ready, ⟨hs, ?_⟩, by scalar_tac, hdepth, rfl, rfl⟩
    simp [previewInventory, seenInventory, agendaInventory, Inventory.append, Inventory.empty,
      callIds, hcopy, hquery]

def Slot.event : required_schedule.Slot → Option search.SearchStep
  | .Speculated _ | .SlotLimit _ => none
  | .Emitted d a s => some (.Emitted d a s.required)
  | .Complete d a u => some (.Complete d a u)
  | .DepthLimit d a u => some (.DepthLimit d a u)

def Slot.source {P : Program} {q : Rel} (state : required_schedule.ScheduledSearch) :
    required_schedule.Slot → Prop
  | .Speculated next =>
    next.required = state.required ∧ next.policy = state.policy ∧
      next.slot.val = state.slot.val + 1 ∧ next.preview.mode = state.preview.mode ∧
      ScheduledAt nm names P q next
  | .Emitted _ _ next =>
    next.policy = state.policy ∧ next.slot.val = state.slot.val + 1 ∧
      next.preview = state.preview ∧ ScheduledAt nm names P q next
  | .SlotLimit next => next = state
  | .Complete .. | .DepthLimit .. => True

theorem policy_advance_eq (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (implementation : required_schedule.Policy) (state : search.Search) :
    required_schedule.Policy.advance implementation state = (policy nil P q arena implementation).advance state := by
  cases implementation with
  | Planned _ | Word _ _ => rfl
  | Optimized config => exact scheduledConfig_advance_eq config state
  | Preimage config => exact scheduledPreimage_advance_eq config state
  | Registry config plans => exact scheduledConfig_advance_view config state (some plans.deref)

theorem policy_advance_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (implementation : required_schedule.Policy)
    (hs : SearchAt nm names P q state) (hsyms : PolicySymbolsAt nm P implementation)
    (hr : Room state.unfolding.arena
      ((policy (nm none) P q state.unfolding.arena implementation).budget state.depth.val)) :
    required_schedule.Policy.advance implementation state ⦃
      PolicyStep nm names (policy (nm none) P q state.unfolding.arena implementation) state ⦄ := by
  rw [policy_advance_eq (nm none) P q state.unfolding.arena]
  cases implementation with
  | Planned cap => exact search_advance_planned_spec hnm hnames state cap hs hr
  | Word syms cap => exact search_advance_word_spec hnm hnames state syms cap hs hsyms hr
  | Optimized config =>
    exact search_advance_alias_spec hnm hnames state config.sorts.deref (configView config)
      hs hsyms.1 hsyms.2 hr
  | Preimage config =>
    exact search_advance_preimage_spec hnm hnames state (preimageConfigView config) hs hsyms hr
  | Registry config plans =>
    change (do
      let (event, _) ← state.advance_with_plans config.sorts.deref (configView config) plans.deref
      ok event) ⦃ PolicyStep nm names (policy (nm none) P q state.unfolding.arena (.Registry config plans)) state ⦄
    step with SearchRegistry.advance_with_plans_spec hnm hnames state config.sorts.deref (configView config)
      plans.deref hs hsyms.2 hsyms.1.1 hsyms.1.2 hr as ⟨event, _, _, _, hstep⟩
    exact hstep

/-- A reserved tick has exactly the existing checked native policy
observation. Other ticks touch only the preview, and slot failure is open. -/
theorem tick_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : required_schedule.ScheduledSearch)
    (hs : ScheduledAt nm names P q state) (hw : PolicySymbolsAt nm P state.policy)
    (hr : state.slot.val < Usize.max → (RwLog.Optimized.Portfolio.select state.slot.val).1 = 0 →
      Room state.required.unfolding.arena
        ((policy (nm none) P q state.required.unfolding.arena state.policy).budget state.required.depth.val)) :
    required_schedule.ScheduledSearch.tick state ⦃ out =>
      Slot.source (nm := nm) (names := names) (P := P) (q := q) state out ∧
      (match out with
      | .SlotLimit _ => state.slot.val = Usize.max
      | .Speculated _ =>
        state.slot.val < Usize.max ∧ (RwLog.Optimized.Portfolio.select state.slot.val).1 ≠ 0
      | .Emitted .. | .Complete .. | .DepthLimit .. =>
        state.slot.val < Usize.max ∧ (RwLog.Optimized.Portfolio.select state.slot.val).1 = 0 ∧
        ∃ event, Slot.event out = some event ∧
          PolicyStep nm names (policy (nm none) P q state.required.unfolding.arena state.policy)
            state.required event) ⦄ := by
  rw [required_schedule.ScheduledSearch.tick]
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, by scalar_tac⟩
  · have hslot : state.slot.val < Usize.max := by scalar_tac
    step with portfolio_select_spec state.slot as ⟨owner, checks, hselected⟩
    have howner := congrArg Prod.fst hselected
    change owner.val = (RwLog.Optimized.Portfolio.select state.slot.val).1 at howner
    step with Usize.add_spec (x := state.slot) (y := 1#usize) (by scalar_tac) as ⟨nextSlot, hnextSlot⟩
    split
    · have ho : (RwLog.Optimized.Portfolio.select state.slot.val).1 = 0 := by scalar_tac
      step with policy_advance_spec hnm hnames state.required state.policy hs.required hw (hr hslot ho)
        as ⟨event, hevent⟩
      cases event with
      | Emitted depth answers next =>
        rw [WP.spec_ok]
        exact ⟨⟨rfl, hnextSlot, rfl, hevent.status.1, hevent.status.2.1 ▸ hs.preview⟩,
          hslot, ho, _, rfl, hevent⟩
      | Complete depth answers unfolding | DepthLimit depth answers unfolding =>
        rw [WP.spec_ok]
        exact ⟨trivial, hslot, ho, _, rfl, hevent⟩
    · have ho : (RwLog.Optimized.Portfolio.select state.slot.val).1 ≠ 0 := by scalar_tac
      step with preview_tick_spec state.preview as ⟨nextPreview, hpreview, hmode⟩
      exact ⟨⟨rfl, rfl, hnextSlot, hmode, hs.required, hpreview.trans hs.preview⟩, hslot, ho⟩

end RwLogVerified.RequiredSchedule
