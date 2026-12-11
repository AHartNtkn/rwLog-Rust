import RwLogVerified.ParallelSource

/-!
# Bounded cooperative parallel service

A service unit executes one enabled coordinator event. Worker and message
probes are charged independently of scanned rule entries. Exhausted service
leaves the owning source cursor available.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog
open RwLogVerified.ParallelClosure (snapshot model_pending factsIn_subset mem_factsIn)
open RwLogVerified.ParallelSource (SourceAt FinishAt)

namespace RwLogVerified.ParallelService

abbrev Coordinator := parallel_closure.Coordinator
abbrev Selection := parallel_closure.enabled.Selection
abbrev Source := parallel_source.SourceClosure
abbrev Work := parallel_source.service.Work

def WorkerReady (state : Coordinator) (worker : Nat) : Prop :=
  ∃ queue, state.workers.val[worker]? = some queue ∧ queue.next.val < queue.facts.val.length

def MessageReady (state : Coordinator) (fact : Nat) : Prop :=
  state.phases.val[fact]? = some .InFlight

def SelectionAt (state : Coordinator) : Selection → Prop
  | .Idle => (snapshot state).complete = true
  | .Expand worker probes =>
    WorkerReady state worker.val ∧ (∀ i < worker.val, ¬ WorkerReady state i) ∧
      probes.val = worker.val + 1
  | .Deliver fact probes =>
    (snapshot state).pending = ∅ ∧ MessageReady state fact.val ∧
      (∀ i < fact.val, ¬ MessageReady state i) ∧ probes.val = fact.val + 1

private def First (candidate : Nat → Prop) (index probes : Usize) : Prop :=
  candidate index.val ∧ (∀ j < index.val, ¬ candidate j) ∧ probes.val = index.val + 1

private def WorkerScanAt (state : Coordinator) : Selection → Prop
  | .Idle => ∀ worker, ¬ WorkerReady state worker
  | .Expand worker probes => First (WorkerReady state) worker probes
  | .Deliver .. => False

private def MessageScanAt (state : Coordinator) : Selection → Prop
  | .Idle => ∀ fact, ¬ MessageReady state fact
  | .Expand .. => False
  | .Deliver fact probes => First (MessageReady state) fact probes

private theorem worker_loop_spec (state : Coordinator) (worker : Usize)
    (hb : worker.val ≤ state.workers.val.length) (hp : ∀ i < worker.val, ¬ WorkerReady state i) :
    parallel_closure.enabled.first_ready_loop state worker ⦃ result => WorkerScanAt state result ⦄ := by
  unfold parallel_closure.enabled.first_ready_loop
  apply loop.spec_decr_nat (fun (i : Usize) => state.workers.val.length - i.val)
    (fun i => i.val ≤ state.workers.val.length ∧ ∀ j < i.val, ¬ WorkerReady state j)
  · intro i ⟨ib, prefixReady⟩
    unfold parallel_closure.enabled.first_ready_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : i.val < state.workers.val.length := by scalar_tac
      step with Vec.index_usize_spec state.workers i hi as ⟨queue, he⟩
      have hentry : state.workers.val[i.val]? = some queue :=
        (List.getElem?_eq_getElem hi).trans (congrArg some he.symm)
      split
      · rename_i hr
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨probes, hprobes⟩
        exact ⟨⟨queue, hentry, by scalar_tac⟩, prefixReady, by scalar_tac⟩
      · rename_i hiq
        have noReady : ¬ WorkerReady state i.val := by
          rintro ⟨other, hc, hr⟩
          rw [hentry, Option.some.injEq] at hc
          subst other
          scalar_tac
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn : next.val = i.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        by_cases hlt : j < i.val
        · exact prefixReady j hlt
        · have heq : j = i.val := by omega
          exact heq.symm ▸ noReady
    · rename_i hge
      rw [WP.spec_ok]
      intro j h
      obtain ⟨queue, hq, _⟩ := h
      have hj := (List.getElem?_eq_some_iff.mp hq).1
      exact prefixReady j (by scalar_tac) ⟨queue, hq, by assumption⟩
  · exact ⟨hb, hp⟩

private theorem message_loop_spec (state : Coordinator) (fact : Usize)
    (hb : fact.val ≤ state.phases.val.length) (hp : ∀ i < fact.val, ¬ MessageReady state i) :
    parallel_closure.enabled.first_message_loop state fact ⦃ result => MessageScanAt state result ⦄ := by
  unfold parallel_closure.enabled.first_message_loop
  apply loop.spec_decr_nat (fun (i : Usize) => state.phases.val.length - i.val)
    (fun i => i.val ≤ state.phases.val.length ∧ ∀ j < i.val, ¬ MessageReady state j)
  · intro i ⟨ib, prefixReady⟩
    unfold parallel_closure.enabled.first_message_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : i.val < state.phases.val.length := by scalar_tac
      step with Vec.index_usize_spec state.phases i hi as ⟨phase, he⟩
      have hentry : state.phases.val[i.val]? = some phase :=
        (List.getElem?_eq_getElem hi).trans (congrArg some he.symm)
      have skip (hneq : phase ≠ .InFlight) (next : Usize) (hn : next.val = i.val + 1) :
          next.val ≤ state.phases.val.length ∧ (∀ j < next.val, ¬ MessageReady state j) ∧
            state.phases.val.length - next.val < state.phases.val.length - i.val := by
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        by_cases hlt : j < i.val
        · exact prefixReady j hlt
        · have heq : j = i.val := by omega
          intro hj
          unfold MessageReady at hj
          rw [heq, hentry] at hj
          exact hneq (Option.some.inj hj)
      cases phase with
      | InFlight =>
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨probes, hprobes⟩
        exact ⟨hentry, prefixReady, by scalar_tac⟩
      | Unseen | Pending | Expanded =>
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        exact skip (by decide) next (by scalar_tac)
    · rename_i hge
      rw [WP.spec_ok]
      intro j h
      have hj := (List.getElem?_eq_some_iff.mp h).1
      exact prefixReady j (by scalar_tac) h
  · exact ⟨hb, hp⟩

private theorem ready_of_pending (state : Coordinator) (hs : ParallelClosure.Inv state)
    (hp : (snapshot state).pending.Nonempty) : ∃ i, WorkerReady state i := by
  obtain ⟨fact, hfact⟩ := hp
  have hphase : fact < state.phases.val.length := by
    have ha := hfact
    rw [model_pending] at ha
    exact Finset.mem_range.mp (factsIn_subset _ _ ha)
  have hrule : fact < state.rules.val.length := hs.phaseLength ▸ hphase
  let worker := state.rules.val[fact].owner.val
  have hw : worker < state.workers.val.length := (hs.rules _ (List.getElem_mem hrule)).1
  have howner : ParallelClosure.owner state.rules.val fact = worker := by
    simp [ParallelClosure.owner, List.getElem?_eq_getElem hrule, worker]
  have hmem : fact ∈ ParallelClosure.owned (ParallelClosure.owner state.rules.val) worker
      (snapshot state).pending := Finset.mem_filter.mpr ⟨hfact, howner⟩
  have hq := (hs.queues worker hw).suffix
  rw [← hq, List.mem_toFinset] at hmem
  have hlt : state.workers.val[worker].next.val < state.workers.val[worker].facts.val.length := by
    by_contra! hh
    have hids : (ParallelClosure.ids state.workers.val[worker]).length ≤
        state.workers.val[worker].next.val := by simpa [ParallelClosure.ids] using hh
    simp [List.drop_eq_nil_of_le hids] at hmem
  exact ⟨worker, state.workers.val[worker], List.getElem?_eq_getElem hw, hlt⟩

theorem choose_spec (state : Coordinator) (hs : ParallelClosure.Inv state) :
    parallel_closure.enabled.choose state ⦃ result => SelectionAt state result ⦄ := by
  have workers := worker_loop_spec state 0#usize (by simp) (by simp)
  have messages := message_loop_spec state 0#usize (by simp) (by simp)
  unfold parallel_closure.enabled.choose
  split
  · rename_i hpending
    have hpos : 0 < state.pending.val := by scalar_tac
    have hp : (snapshot state).pending.Nonempty := Finset.card_pos.mp (hs.pending ▸ hpos)
    unfold parallel_closure.enabled.first_ready
    refine WP.spec_mono workers ?_
    intro result h
    cases result with
    | Idle =>
      obtain ⟨i, hi⟩ := ready_of_pending state hs hp
      exact False.elim (h i hi)
    | Expand _ _ => exact h
    | Deliver _ _ => exact False.elim h
  · rename_i hpending
    have hzero : state.pending.val = 0 := by scalar_tac
    have hp : (snapshot state).pending = ∅ := Finset.card_eq_zero.mp (hs.pending ▸ hzero)
    split
    · rename_i hflight
      have hpos : 0 < state.in_flight.val := by scalar_tac
      have hm : (snapshot state).inFlight.Nonempty := Finset.card_pos.mp (hs.inFlight ▸ hpos)
      unfold parallel_closure.enabled.first_message
      refine WP.spec_mono messages ?_
      intro result h
      cases result with
      | Idle =>
        obtain ⟨i, hi⟩ := hm
        exact False.elim (h i (mem_factsIn.mp hi))
      | Expand _ _ => exact False.elim h
      | Deliver _ _ => exact ⟨hp, h⟩
    · rename_i hflight
      have hzero : state.in_flight.val = 0 := by scalar_tac
      have hf : (snapshot state).inFlight = ∅ := Finset.card_eq_zero.mp (hs.inFlight ▸ hzero)
      simp [WP.spec_ok, SelectionAt, RwLog.Optimized.ParallelClosure.State.complete, hp, hf]

private theorem result_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = ok x ∧ p x := by
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem bind_returns {α β : Type} {m : Result α} {next : α → Result β} {out : β}
    (h : Aeneas.Std.bind m next = ok out) : ∃ x, m = ok x ∧ next x = ok out := by
  have hw : Aeneas.Std.bind m next ⦃ _ => True ⦄ := h.symm ▸ (WP.spec_ok out).mpr trivial
  cases m using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [Aeneas.Std.bind_ok] using h⟩
  | vis e k =>
    rw [Aeneas.Std.bind_vis] at hw
    exact ((WP.spec_vis _ _).mp hw).elim
  | div =>
    rw [Aeneas.Std.bind_div] at hw
    exact (WP.spec_div.mp hw).elim

private theorem expands_when_ready (state : Coordinator) (worker : Usize) (event : parallel_closure.Event)
    (after : Coordinator) (hr : WorkerReady state worker.val)
    (he : state.apply (.Expand worker) = ok (event, after)) :
    ∃ fact scanned sent, event = .Expanded fact scanned sent := by
  obtain ⟨readyQueue, hentry, hready⟩ := hr
  have hi := (List.getElem?_eq_some_iff.mp hentry).1
  change state.expand worker = _ at he
  unfold parallel_closure.Coordinator.expand at he
  dsimp only at he
  rw [ite_eq_right (show ¬ worker ≥ state.workers.len by scalar_tac)] at he
  obtain ⟨⟨queue, put⟩, hread, he⟩ := bind_returns he
  unfold Vec.index_mut at hread
  obtain ⟨⟨raw, back⟩, hread, hr⟩ := bind_returns hread
  change state.workers.slice.index_mut_usize worker = ok (raw, back) at hread
  have hreadSpec := Slice.index_mut_usize_spec state.workers.slice worker hi
  rw [hread, WP.spec_ok] at hreadSpec
  have hraw : raw = readyQueue := hreadSpec.1.trans (List.getElem?_eq_some_iff.mp hentry).2
  have hqueue : queue = readyQueue :=
    (congrArg Prod.fst (Result.ok_injective hr)).symm.trans hraw
  change (if queue.next ≥ queue.facts.len then _ else _) = _ at he
  rw [ite_eq_right (show ¬ queue.next ≥ queue.facts.len by rw [hqueue]; scalar_tac)] at he
  obtain ⟨fact, _, he⟩ := bind_returns he
  obtain ⟨rule, _, he⟩ := bind_returns he
  obtain ⟨⟨sent, phases⟩, _, he⟩ := bind_returns he
  obtain ⟨_, _, he⟩ := bind_returns he
  obtain ⟨⟨_, _⟩, _, he⟩ := bind_returns he
  obtain ⟨_, _, he⟩ := bind_returns he
  obtain ⟨_, _, he⟩ := bind_returns he
  exact ⟨fact, rule.consequences.len, sent, (congrArg Prod.fst (Result.ok_injective he)).symm⟩

private theorem delivers_when_ready (state : Coordinator) (fact : Usize) (event : parallel_closure.Event)
    (after : Coordinator) (hr : MessageReady state fact.val)
    (he : state.apply (.Deliver fact) = ok (event, after)) :
    ∃ worker, event = .Published fact worker := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  change state.deliver fact = _ at he
  unfold parallel_closure.Coordinator.deliver at he
  dsimp only at he
  rw [ite_eq_right (show ¬ fact ≥ state.phases.len by scalar_tac)] at he
  obtain ⟨phase, hread, he⟩ := bind_returns he
  have hreadSpec := Vec.index_usize_spec state.phases fact hi
  change state.phases.index_usize fact = ok phase at hread
  rw [hread, WP.spec_ok] at hreadSpec
  have hphase : phase = .InFlight := hreadSpec.trans (List.getElem?_eq_some_iff.mp hr).2
  rw [hphase] at he
  dsimp only at he
  obtain ⟨rule, _, he⟩ := bind_returns he
  obtain ⟨_, _, he⟩ := bind_returns he
  obtain ⟨⟨_, _⟩, _, he⟩ := bind_returns he
  obtain ⟨_, _, he⟩ := bind_returns he
  obtain ⟨_, _, he⟩ := bind_returns he
  exact ⟨rule.owner, (congrArg Prod.fst (Result.ok_injective he)).symm⟩


variable {nm : Option Nat → Sym} {names : Nat → Name}

def Enabled (state : Coordinator) : parallel_closure.Action → Prop
  | .Expand worker => WorkerReady state worker.val
  | .Deliver fact => MessageReady state fact.val

private theorem raw_apply_of_source {state next : Source} {action : parallel_closure.Action}
    {event : parallel_closure.Event} (h : state.apply action = ok (event, next)) :
    state.coordinator.apply action = ok (event, next.coordinator) := by
  unfold parallel_source.SourceClosure.apply at h
  obtain ⟨⟨selected, after⟩, hc, hremain⟩ := bind_returns h
  obtain ⟨he, hn⟩ := Prod.mk.inj (Result.ok_injective hremain)
  rw [← he, ← hn]
  exact hc

/-- Enabled readouts commit one event through the existing native API. -/
theorem enabled_apply_spec (P : Program) (q : Rel) (state : Source) (action : parallel_closure.Action)
    (hs : SourceAt nm names P q state) (he : Enabled state.coordinator action) :
    state.apply action ⦃ event next =>
      SourceAt nm names P q next ∧ next.source = state.source ∧
      ParallelClosure.StepAt state.coordinator next.coordinator action event ∧
      state.apply action = ok (event, next) ∧ (ParallelClosure.actionOf event).isSome = true ⦄ := by
  obtain ⟨⟨event, next⟩, happly, hnext, hsource, _, _, hstep⟩ :=
    result_of_spec (ParallelSource.apply_spec P q state action hs)
  have hraw := raw_apply_of_source happly
  rw [happly, WP.spec_ok]
  refine ⟨hnext, hsource, hstep, rfl, ?_⟩
  cases action with
  | Expand worker =>
    obtain ⟨fact, scanned, sent, h⟩ := expands_when_ready state.coordinator worker event next.coordinator he hraw
    simp [h, ParallelClosure.actionOf]
  | Deliver fact =>
    obtain ⟨worker, h⟩ := delivers_when_ready state.coordinator fact event next.coordinator he hraw
    simp [h, ParallelClosure.actionOf]

private def edgeWord : parallel_closure.Event → Usize
  | .Expanded _ scanned _ => scanned
  | _ => 0#usize

private theorem edgeWord_val (event : parallel_closure.Event) :
    (edgeWord event).val = ParallelClosure.scanCharge event := by
  cases event <;> rfl

private theorem usize_le_u64 : Usize.max ≤ U64.max := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h, U64.max_eq]

private theorem max_product (a b : Nat) (ha : a ≤ Usize.max) (hb : b ≤ Usize.max) :
    a * b ≤ U128.max :=
  (Nat.mul_le_mul (ha.trans usize_le_u64) (hb.trans usize_le_u64)).trans (by norm_num [U64.max_eq, U128.max_eq])

private theorem usize_le_u128 : Usize.max ≤ U128.max := by
  simpa only [Nat.mul_one] using max_product Usize.max 1 (Nat.le_refl _) (by scalar_tac)

private theorem record_room (count total credit : Nat) (hcount : count < Usize.max)
    (h : total ≤ count * Usize.max) (hc : credit ≤ Usize.max) :
    total + credit ≤ U128.max := by
  calc
    total + credit ≤ (count + 1) * Usize.max := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ U128.max := max_product _ _ (by omega) (by rfl)

private structure WorkFits (work : Work) : Prop where
  workers : work.worker_probes.val ≤ work.actions.val * Usize.max
  messages : work.message_probes.val ≤ work.actions.val * Usize.max
  edges : work.edge_scans.val ≤ work.actions.val * Usize.max

private theorem record_body (work : Work) (workers messages : Usize) (event : parallel_closure.Event) :
    work.record workers messages event = (do
      let actions ← work.actions + 1#usize
      let w ← lift (UScalar.cast .U128 workers)
      let workerProbes ← work.worker_probes + w
      let m ← lift (UScalar.cast .U128 messages)
      let messageProbes ← work.message_probes + m
      let e ← lift (UScalar.cast .U128 (edgeWord event))
      let edgeScans ← work.edge_scans + e
      ok ⟨actions, workerProbes, messageProbes, edgeScans⟩) := by
  cases event <;> simp only [parallel_source.service.Work.record, Aeneas.Std.bind_ok, edgeWord]

private theorem record_spec (work : Work) (workers messages : Usize)
    (event : parallel_closure.Event) (hu : work.actions.val < Usize.max) (hfit : WorkFits work) :
    work.record workers messages event ⦃ next =>
      next.actions.val = work.actions.val + 1 ∧
      next.worker_probes.val = work.worker_probes.val + workers.val ∧
      next.message_probes.val = work.message_probes.val + messages.val ∧
      next.edge_scans.val = work.edge_scans.val + ParallelClosure.scanCharge event ∧
      WorkFits next ⦄ := by
  have hworker : workers.val ≤ Usize.max := by scalar_tac
  have hmessage : messages.val ≤ Usize.max := by scalar_tac
  have hedge : (edgeWord event).val ≤ Usize.max := by scalar_tac
  rw [record_body]
  let edges := edgeWord event
  step with Usize.add_spec (x := work.actions) (y := 1#usize) (by scalar_tac) as ⟨actions, hactions⟩
  step with UScalar.cast_inBounds_spec .U128 workers (by
    simpa only [UScalar.max_UScalarTy_U128_eq] using hworker.trans usize_le_u128) as ⟨w, hw⟩
  step with U128.add_spec (x := work.worker_probes) (y := w)
    (hw.symm ▸ record_room _ _ _ hu hfit.workers hworker) as ⟨newW, hnewW⟩
  step with UScalar.cast_inBounds_spec .U128 messages (by
    simpa only [UScalar.max_UScalarTy_U128_eq] using hmessage.trans usize_le_u128) as ⟨m, hm⟩
  step with U128.add_spec (x := work.message_probes) (y := m)
    (hm.symm ▸ record_room _ _ _ hu hfit.messages hmessage) as ⟨newM, hnewM⟩
  step with UScalar.cast_inBounds_spec .U128 edges (by
    simpa only [UScalar.max_UScalarTy_U128_eq] using hedge.trans usize_le_u128) as ⟨e, he⟩
  step with U128.add_spec (x := work.edge_scans) (y := e)
    (by rw [he]; exact record_room _ _ _ hu hfit.edges hedge) as ⟨newE, hnewE⟩
  have ha : actions.val = work.actions.val + 1 := by scalar_tac
  have hW : newW.val = work.worker_probes.val + workers.val := by scalar_tac
  have hM : newM.val = work.message_probes.val + messages.val := by scalar_tac
  have hE : newE.val = work.edge_scans.val + (edgeWord event).val := by scalar_tac
  refine ⟨ha, hW, hM, hE.trans (by rw [edgeWord_val]), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have hb := hfit.workers
    change newW.val ≤ actions.val * Usize.max
    rw [ha, hW, Nat.add_mul, Nat.one_mul]
    omega
  · have hb := hfit.messages
    change newM.val ≤ actions.val * Usize.max
    rw [ha, hM, Nat.add_mul, Nat.one_mul]
    omega
  · have hb := hfit.edges
    change newE.val ≤ actions.val * Usize.max
    rw [ha, hE, Nat.add_mul, Nat.one_mul]
    omega


def selectedAction : Selection → Option parallel_closure.Action
  | .Idle => none
  | .Expand worker _ => some (.Expand worker)
  | .Deliver fact _ => some (.Deliver fact)

private def workerWord : Selection → Usize
  | .Expand _ probes => probes
  | _ => 0#usize

private def messageWord : Selection → Usize
  | .Deliver _ probes => probes
  | _ => 0#usize

private theorem selector_enabled (state : Coordinator) (selection : Selection)
    (action : parallel_closure.Action) (hs : SelectionAt state selection)
    (ha : selectedAction selection = some action) : Enabled state action := by
  cases selection with
  | Idle => simp [selectedAction] at ha
  | Expand worker probes =>
    simp only [selectedAction, Option.some.injEq] at ha
    subst action
    exact hs.1
  | Deliver fact probes =>
    simp only [selectedAction, Option.some.injEq] at ha
    subst action
    exact hs.2.1

private theorem workerCharge_le (state : Coordinator) (selection : Selection)
    (hs : SelectionAt state selection) :
    (workerWord selection).val ≤ state.workers.val.length := by
  cases selection with
  | Idle | Deliver _ _ => simp [workerWord]
  | Expand worker probes =>
    obtain ⟨queue, hq, _⟩ := hs.1
    have hlt := (List.getElem?_eq_some_iff.mp hq).1
    have hp := hs.2.2
    change probes.val ≤ state.workers.val.length
    omega

private theorem messageCharge_le (state : Coordinator) (selection : Selection)
    (hs : SelectionAt state selection) :
    (messageWord selection).val ≤ state.phases.val.length := by
  cases selection with
  | Idle | Expand _ _ => simp [messageWord]
  | Deliver fact probes =>
    have hlt := (List.getElem?_eq_some_iff.mp hs.2.1).1
    have hp := hs.2.2.2
    change probes.val ≤ state.phases.val.length
    omega

/-- A checked service step records the chosen action and the exact native
event, with no unsuccessful poll in the service history. -/
inductive ServiceTrace (start : Source) : List (Selection × parallel_closure.Event) → Source → Prop where
  | empty : ServiceTrace start [] start
  | push {history : List (Selection × parallel_closure.Event)} {current next : Source}
      {selection : Selection} {action : parallel_closure.Action} {event : parallel_closure.Event}
      (previous : ServiceTrace start history current)
      (selected : SelectionAt current.coordinator selection)
      (action_eq : selectedAction selection = some action)
      (applied : current.apply action = ok (event, next))
      (active : (ParallelClosure.actionOf event).isSome = true) :
    ServiceTrace start (history ++ [(selection, event)]) next

private theorem push_interleaving {initial current next : Source}
    {requests : List parallel_closure.Action} {events : List parallel_closure.Event}
    {action : parallel_closure.Action} {event : parallel_closure.Event}
    (before : ParallelSource.Interleaving initial requests events current)
    (applied : current.apply action = ok (event, next)) :
    ParallelSource.Interleaving initial (requests ++ [action]) (events ++ [event]) next := by
  induction before with
  | stop state => exact .step applied (.stop _)
  | step hs _ ih => exact .step hs (ih applied)

private def requests (history : List (Selection × parallel_closure.Event)) :
    List parallel_closure.Action :=
  history.filterMap fun step => selectedAction step.1

theorem ServiceTrace.erases {start final : Source} {history : List (Selection × parallel_closure.Event)}
    (trace : ServiceTrace start history final) :
    ParallelSource.Interleaving start (requests history) (history.map Prod.snd) final ∧
      (ParallelClosure.logicalActions (history.map Prod.snd)).length = history.length := by
  induction trace with
  | empty => exact ⟨.stop _, rfl⟩
  | @push history previous next selection action event trace hchoice haction happlied hactive ih =>
    constructor
    · simpa [requests, haction] using push_interleaving ih.1 happlied
    · have h := ih.2
      unfold ParallelClosure.logicalActions at h ⊢
      simp only [List.map_append, List.map_singleton, List.filterMap_append, List.length_append, h,
        List.length_singleton]
      cases ha : ParallelClosure.actionOf event <;> simp_all

private structure LedgerAt (history : List (Selection × parallel_closure.Event)) (work : Work) : Prop where
  actions : work.actions.val = history.length
  workers : work.worker_probes.val = (history.map fun entry => (workerWord entry.1).val).sum
  messages : work.message_probes.val = (history.map fun entry => (messageWord entry.1).val).sum
  edges : work.edge_scans.val = (history.map fun entry => ParallelClosure.scanCharge entry.2).sum

private structure ProgressAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (initial current : Source) (budget : Usize) (work : Work) : Prop where
  valid : SourceAt nm names P q current
  source : current.source = initial.source
  counts : WorkFits work
  within : work.actions.val ≤ budget.val
  workers : current.coordinator.workers.val.length = initial.coordinator.workers.val.length
  phases : current.coordinator.phases.val.length = initial.coordinator.phases.val.length
  workerBound : work.worker_probes.val ≤ work.actions.val * initial.coordinator.workers.val.length
  messageBound : work.message_probes.val ≤ work.actions.val * initial.coordinator.phases.val.length
  history : ∃ history, ServiceTrace initial history current ∧ LedgerAt history work

private theorem advance_selected_spec {done : Type} (P : Program) (q : Rel)
    (initial current : Source) (budget : Usize) (work : Work)
    (hp : ProgressAt nm names P q initial current budget work)
    (selection : Selection) (action : parallel_closure.Action)
    (hs : SelectionAt current.coordinator selection) (ha : selectedAction selection = some action)
    (hroom : work.actions.val < budget.val) :
    (do
      let (event, next) ← current.apply action
      let charge ← work.record (workerWord selection) (messageWord selection) event
      ok (cont (next, charge) : ControlFlow (Source × Work) done)) ⦃ out =>
        match out with
        | .cont (next, charge) =>
          ProgressAt nm names P q initial next budget charge ∧ charge.actions.val = work.actions.val + 1
        | .done _ => False ⦄ := by
  have hen := selector_enabled current.coordinator selection action hs ha
  step with enabled_apply_spec P q current action hp.valid hen
    as ⟨event, next, hnext, he, hstep, happlied, hactive⟩
  step with record_spec work (workerWord selection) (messageWord selection) event
    (by scalar_tac) hp.counts as ⟨out, hac, hwork, hmessage, hedges, hf⟩
  obtain ⟨history, htrace, hledger⟩ := hp.history
  obtain ⟨_, _, _, _, hInitialInv, _⟩ := hp.valid.graph
  have hworker := (workerCharge_le current.coordinator selection hs).trans_eq hp.workers
  have hmessages := (messageCharge_le current.coordinator selection hs).trans_eq hp.phases
  have workerRoom := hp.workerBound
  have messageRoom := hp.messageBound
  refine ⟨⟨hnext, he.trans hp.source, hf, by omega, hstep.workerCount.trans hp.workers,
    ?_, ?_, ?_, ?_⟩, hac⟩
  · rw [hstep.invariant.phaseLength, hstep.graph, ← hInitialInv.phaseLength, hp.phases]
  · rw [hwork, hac, Nat.add_mul, Nat.one_mul]
    omega
  · rw [hmessage, hac, Nat.add_mul, Nat.one_mul]
    omega
  · refine ⟨history ++ [(selection, event)], .push htrace hs ha happlied hactive, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hac, hledger.actions]
    · simp [hwork, hledger.workers]
    · simp [hmessage, hledger.messages]
    · simp [hedges, hledger.edges]

private theorem advance_loop_spec (P : Program) (q : Rel) (initial current : Source)
    (budget : Usize) (work : Work) (hp : ProgressAt nm names P q initial current budget work) :
    parallel_source.service.advance_loop current budget work ⦃ result =>
      let (next, actions, workers, messages, edges) := result
      ProgressAt nm names P q initial next budget ⟨actions, workers, messages, edges⟩ ∧
        ((snapshot next.coordinator).complete = true ∨ actions.val = budget.val) ⦄ := by
  unfold parallel_source.service.advance_loop
  apply loop.spec_decr_nat (fun (state : Source × Work) => budget.val - state.2.actions.val)
    (fun state => ProgressAt nm names P q initial state.1 budget state.2)
  · intro ⟨source, accumulated⟩ hsofar
    unfold parallel_source.service.advance_loop.body
    dsimp only
    split
    · rename_i hlt
      have hbudget : accumulated.actions.val < budget.val := by scalar_tac
      obtain ⟨_, _, _, _, hi, _⟩ := hsofar.valid.graph
      step with choose_spec source.coordinator hi as ⟨selection, hselection⟩
      cases selection with
      | Idle => exact (WP.spec_ok _).mpr ⟨hsofar, Or.inl hselection⟩
      | Expand worker probes =>
        dsimp only
        refine WP.spec_mono (advance_selected_spec P q initial source budget accumulated hsofar
          (.Expand worker probes) (.Expand worker) hselection rfl hbudget) ?_
        intro flow h
        cases flow with
        | done _ => exact False.elim h
        | cont pair => exact ⟨h.1, by have hstep := h.2; omega⟩
      | Deliver fact probes =>
        dsimp only
        refine WP.spec_mono (advance_selected_spec P q initial source budget accumulated hsofar
          (.Deliver fact probes) (.Deliver fact) hselection rfl hbudget) ?_
        intro flow h
        cases flow with
        | done _ => exact False.elim h
        | cont pair => exact ⟨h.1, by have hstep := h.2; omega⟩
    · rename_i hge
      have hc := hsofar.within
      exact (WP.spec_ok _).mpr ⟨hsofar, Or.inr (by scalar_tac)⟩
  · exact hp

private theorem advance_spec (P : Program) (q : Rel) (source : Source) (budget : Usize)
    (hs : SourceAt nm names P q source) :
    parallel_source.service.advance source budget ⦃ next work =>
      ProgressAt nm names P q source next budget work ∧
        ((snapshot next.coordinator).complete = true ∨ work.actions.val = budget.val) ⦄ := by
  let initial : Work := ⟨0#usize, 0#u128, 0#u128, 0#u128⟩
  have hstart : ProgressAt nm names P q source source budget initial := by
    refine ⟨hs, rfl, ⟨by simp [initial], by simp [initial], by simp [initial]⟩, by simp [initial],
      rfl, rfl, by simp [initial], by simp [initial], [], .empty, ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold parallel_source.service.advance
  change WP.spec (Aeneas.Std.bind (parallel_source.service.advance_loop source budget initial) _) _
  apply WP.spec_bind (advance_loop_spec P q source source budget initial hstart)
  rintro ⟨next, actions, workers, messages, edges⟩ hprogress
  exact (WP.spec_ok _).mpr hprogress


/-- The exact accounted service prefix and the existing checked finish
contract, including independent bounds on all three scanning charges. -/
def RunAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (initial : Source) (budget : Usize) (run : parallel_source.service.Run) : Prop :=
  ∃ last, ProgressAt nm names P q initial last budget run.work ∧
    ((snapshot last.coordinator).complete = true ∨ run.work.actions.val = budget.val) ∧
    FinishAt nm names P q last run.outcome ∧
    run.work.edge_scans.val ≤ ∑ fact ∈ Finset.range initial.coordinator.rules.val.length,
      (ParallelClosure.targets initial.coordinator.rules.val fact).length

theorem run_spec (P : Program) (q : Rel) (initial : Source) (budget : Usize)
    (hs : SourceAt nm names P q initial) (hr : Room initial.source.unfolding.arena 1) :
    parallel_source.service.run initial budget ⦃ result => RunAt nm names P q initial budget result ⦄ := by
  unfold parallel_source.service.run
  step with advance_spec P q initial budget hs as ⟨last, work, hp, hstop⟩
  have hr' : Room last.source.unfolding.arena 1 := by rwa [hp.source]
  step with ParallelSource.finish_spec P q last hp.valid hr' as ⟨outcome, hf⟩
  obtain ⟨history, htrace, hledger⟩ := hp.history
  have hb := (htrace.erases.1.work_bound hs).2
  refine ⟨last, hp, hstop, hf, ?_⟩
  change work.edge_scans.val ≤ _
  rw [hledger.edges]
  simpa only [List.map_map, Function.comp_def] using hb

/-- If service returns a pending cursor, its action allowance was consumed
and the returned cursor retains the exact checked source. -/
theorem paused_spec (P : Program) (q : Rel) (initial : Source) (budget : Usize)
    (hs : SourceAt nm names P q initial) (hr : Room initial.source.unfolding.arena 1) :
    parallel_source.service.run initial budget ⦃ result =>
      match result.outcome with
      | .Pending cursor =>
        SourceAt nm names P q cursor ∧ cursor.source = initial.source ∧
          result.work.actions.val = budget.val ∧ (snapshot cursor.coordinator).complete = false
      | .Complete answers retained =>
        rustAnswerPairs nm retained.unfolding.arena P.sorts.interp answers = P.pairs q ⦄ := by
  refine WP.spec_mono (run_spec P q initial budget hs hr) ?_
  intro result h
  obtain ⟨last, hp, hstop, hf, _⟩ := h
  cases he : result.outcome with
  | Pending cursor =>
    rw [he] at hf
    obtain ⟨eq, hnot⟩ := hf
    subst cursor
    exact ⟨hp.valid, hp.source, hstop.resolve_left (by rw [hnot]; decide), hnot⟩
  | Complete answers retained =>
    rw [he] at hf
    exact hf.2.2.2.2

private theorem complete_at_bound (P : Program) (q : Rel) (initial last : Source)
    (budget : Usize) (work : Work) (hs : SourceAt nm names P q initial)
    (hp : ProgressAt nm names P q initial last budget work) (hused : work.actions.val = budget.val)
    (hbound : 2 * initial.coordinator.rules.val.length ≤ (snapshot initial.coordinator).work + budget.val) :
    (snapshot last.coordinator).complete = true := by
  obtain ⟨history, htrace, hledger⟩ := hp.history
  obtain ⟨hsource, hcount⟩ := htrace.erases
  obtain ⟨_, _, _, _, hcoord⟩ := hsource.preserves hs
  obtain ⟨_, _, _, _, hi, _, _, hstart⟩ := hs.graph
  obtain ⟨_, _, _, _, hend, _⟩ := hp.valid.graph
  have hservice : 2 * initial.coordinator.rules.val.length ≤
      (snapshot initial.coordinator).work + (ParallelClosure.logicalActions (history.map Prod.snd)).length := by
    rwa [hcount, ← hledger.actions, hused]
  obtain ⟨_, ht, hz⟩ := WP.spec_exists (WP.spec_and
    (hcoord.complete_at_event_bound hi hstart hservice) (ParallelClosure.completion_spec last.coordinator hend))
  exact hz.symm.trans ht

/-- The finite protocol bound is an action budget for the actual native
driver. It forces a quiescent exact source report. Previously serviced
external actions contribute to the same protocol bound. -/
theorem service_finishes (P : Program) (q : Rel) (initial : Source) (budget : Usize)
    (hs : SourceAt nm names P q initial) (hr : Room initial.source.unfolding.arena 1)
    (hbound : 2 * initial.coordinator.rules.val.length ≤ (snapshot initial.coordinator).work + budget.val) :
    parallel_source.service.run initial budget ⦃ result =>
      ∃ answers retained, result.outcome = .Complete answers retained ∧
        rustAnswerPairs nm retained.unfolding.arena P.sorts.interp answers = P.pairs q ⦄ := by
  refine WP.spec_mono (run_spec P q initial budget hs hr) ?_
  intro result h
  obtain ⟨last, hp, hstop, hf, _⟩ := h
  have hdone : (snapshot last.coordinator).complete = true :=
    hstop.elim id (fun h => complete_at_bound P q initial last budget result.work hs hp h hbound)
  cases he : result.outcome with
  | Pending cursor =>
    rw [he] at hf
    exact Bool.noConfusion (hf.2.symm.trans hdone)
  | Complete answers retained =>
    rw [he] at hf
    exact ⟨answers, retained, rfl, hf.2.2.2.2⟩

theorem service_work_bound (P : Program) (q : Rel) (initial : Source) (budget : Usize)
    (hs : SourceAt nm names P q initial) (hr : Room initial.source.unfolding.arena 1) :
    parallel_source.service.run initial budget ⦃ result =>
      result.work.actions.val ≤ budget.val ∧
      result.work.worker_probes.val ≤ result.work.actions.val * initial.coordinator.workers.val.length ∧
      result.work.message_probes.val ≤ result.work.actions.val * initial.coordinator.phases.val.length ∧
      result.work.edge_scans.val ≤ ∑ fact ∈ Finset.range initial.coordinator.rules.val.length,
        (ParallelClosure.targets initial.coordinator.rules.val fact).length ⦄ := by
  refine WP.spec_mono (run_spec P q initial budget hs hr) ?_
  rintro result ⟨last, hp, _, _, he⟩
  exact ⟨hp.within, hp.workerBound, hp.messageBound, he⟩

end RwLogVerified.ParallelService
