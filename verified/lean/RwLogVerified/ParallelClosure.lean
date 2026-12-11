import RwLog.Optimized.ParallelClosure
import RwLogVerified.ProducerStreamsInit

/-!
# Native coordinator for finite unary closure

A phase cell represents one fact. Worker vectors keep the exact history of
their published facts. Each private cursor separates expansions already
serviced from work ready to expand. Delivery transfers a fact from the
outstanding set to its owner's suffix.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core

namespace RwLogVerified.ParallelClosure

open parallel_closure (Phase Rule Worker Coordinator)

deriving instance DecidableEq for Phase

def factsIn (phases : List Phase) (tag : Phase) : Finset Nat :=
  (Finset.range phases.length).filter fun fact => phases[fact]? = some tag

@[simp] theorem mem_factsIn {phases : List Phase} {tag : Phase} {fact : Nat} :
    fact ∈ factsIn phases tag ↔ phases[fact]? = some tag := by
  simp only [factsIn, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨(List.getElem?_eq_some_iff.mp h).choose, h⟩⟩

theorem factsIn_subset (phases : List Phase) (tag : Phase) :
    factsIn phases tag ⊆ Finset.range phases.length :=
  Finset.filter_subset _ _

theorem factsIn_disjoint (phases : List Phase) {a b : Phase} (hne : a ≠ b) :
    Disjoint (factsIn phases a) (factsIn phases b) := by
  apply Finset.disjoint_left.mpr
  intro i ia ib
  exact hne (Option.some.inj ((mem_factsIn.mp ia).symm.trans (mem_factsIn.mp ib)))

private theorem factsIn_set (phases : List Phase) (i : Nat) (hi : i < phases.length) (tag want : Phase) :
    factsIn (phases.set i tag) want =
      if tag = want then insert i (factsIn phases want) else (factsIn phases want).erase i := by
  ext j
  by_cases hj : i = j
  · subst j
    by_cases he : tag = want <;> simp [he, hi]
  · by_cases he : tag = want <;> simp [he, hj, Ne.symm hj]

def model (phases : List Phase) : RwLog.Optimized.ParallelClosure.State Nat :=
  ⟨factsIn phases .Pending ∪ factsIn phases .Expanded, factsIn phases .Expanded,
    factsIn phases .InFlight⟩

@[simp] theorem model_pending (phases : List Phase) :
    (model phases).pending = factsIn phases .Pending := by
  ext i
  simp only [RwLog.Optimized.ParallelClosure.State.pending, model, Finset.mem_sdiff, Finset.mem_union]
  have h := factsIn_disjoint phases (by decide : Phase.Pending ≠ .Expanded)
  exact ⟨fun ⟨hle, hne⟩ => hle.elim id (fun hr => (hne hr).elim),
    fun hl => ⟨Or.inl hl, fun hr => Finset.disjoint_left.mp h hl hr⟩⟩

def owner (rules : List Rule) (fact : Nat) : Nat :=
  ((rules[fact]?).map fun rule => rule.owner.val).getD 0

def targets (rules : List Rule) (fact : Nat) : List Usize :=
  ((rules[fact]?).map fun rule => rule.consequences.val).getD []

def targetIds (row : List Usize) : Finset Nat :=
  (row.map fun fact => fact.val).toFinset

def outgoing (rules : List Rule) (fact : Nat) : Finset Nat := targetIds (targets rules fact)

@[simp] theorem mem_targetIds {row : List Usize} {i : Nat} :
    i ∈ targetIds row ↔ ∃ fact ∈ row, fact.val = i := by
  simp [targetIds]

def RulesAt (rules : List Rule) (workers : Nat) : Prop :=
  ∀ rule ∈ rules, rule.owner.val < workers ∧ ∀ fact ∈ rule.consequences.val, fact.val < rules.length

def ids (queue : Worker) : List Nat := queue.facts.val.map fun fact => fact.val

def owned (owner : Nat → Nat) (worker : Nat) (facts : Finset Nat) : Finset Nat :=
  facts.filter fun fact => owner fact = worker

structure QueueAt (owner : Nat → Nat) (worker : Nat) (known pending : Finset Nat)
    (queue : Worker) : Prop where
  bounds : queue.next.val ≤ queue.facts.val.length
  distinct : (ids queue).Nodup
  history : (ids queue).toFinset = owned owner worker known
  suffix : ((ids queue).drop queue.next.val).toFinset = owned owner worker pending

private theorem owned_insert_same {assign : Nat → Nat} {worker fact : Nat} (facts : Finset Nat)
    (howner : assign fact = worker) :
    owned assign worker (insert fact facts) = insert fact (owned assign worker facts) := by
  simp [owned, Finset.filter_insert, howner]

private theorem owned_insert_other {assign : Nat → Nat} {worker fact : Nat} (facts : Finset Nat)
    (howner : assign fact ≠ worker) :
    owned assign worker (insert fact facts) = owned assign worker facts := by
  simp [owned, Finset.filter_insert, howner]

private theorem owned_erase (assign : Nat → Nat) (worker fact : Nat) (facts : Finset Nat) :
    owned assign worker (facts.erase fact) = (owned assign worker facts).erase fact := by
  ext i
  simp [owned]

private theorem owned_erase_other {assign : Nat → Nat} {worker fact : Nat} (facts : Finset Nat)
    (howner : assign fact ≠ worker) :
    owned assign worker (facts.erase fact) = owned assign worker facts := by
  rw [owned_erase]
  apply Finset.erase_eq_of_notMem
  simp [owned, howner]

theorem QueueAt.not_mem {assign : Nat → Nat} {worker : Nat} {known pending : Finset Nat}
    {queue : Worker} (h : QueueAt assign worker known pending queue) (fact : Nat)
    (hnew : fact ∉ known) : fact ∉ ids queue := by
  intro hm
  have hmem : fact ∈ (ids queue).toFinset := List.mem_toFinset.mpr hm
  rw [h.history] at hmem
  exact hnew (Finset.mem_filter.mp hmem).1

theorem QueueAt.push {assign : Nat → Nat} {worker : Nat} {known pending : Finset Nat}
    {queue : Worker} (h : QueueAt assign worker known pending queue) (fact : Usize)
    (hnew : fact.val ∉ known) (howner : assign fact.val = worker)
    (out : Vec Usize) (hout : out.val = queue.facts.val ++ [fact]) :
    QueueAt assign worker (insert fact.val known) (insert fact.val pending) {queue with facts := out} := by
  have hids : ids {queue with facts := out} = ids queue ++ [fact.val] := by simp [ids, hout]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [hout, List.length_append, List.length_singleton]
    have := h.bounds
    omega
  · rw [hids, List.nodup_append]
    refine ⟨h.distinct, by simp, ?_⟩
    intro a hm b hb
    have he : b = fact.val := by simpa using hb
    subst b
    exact fun eq => h.not_mem fact.val hnew (eq ▸ hm)
  · rw [hids, List.toFinset_append, h.history, owned_insert_same _ howner]
    ext i
    simp [or_comm]
  · change ((ids {queue with facts := out}).drop queue.next.val).toFinset = _
    rw [hids, List.drop_append_of_le_length (by simpa [ids] using h.bounds),
      List.toFinset_append, h.suffix, owned_insert_same _ howner]
    ext i
    simp [or_comm]

theorem QueueAt.head {assign : Nat → Nat} {worker : Nat} {known pending : Finset Nat}
    {queue : Worker} (h : QueueAt assign worker known pending queue)
    (hi : queue.next.val < queue.facts.val.length) :
    queue.facts.val[queue.next.val].val ∈ pending ∧
      assign queue.facts.val[queue.next.val].val = worker := by
  have hp : queue.next.val < (ids queue).length := by simpa [ids] using hi
  have hm : (ids queue)[queue.next.val] ∈ ((ids queue).drop queue.next.val).toFinset := by
    apply List.mem_toFinset.mpr
    rw [List.drop_eq_getElem_cons hp]
    exact List.mem_cons_self
  rw [h.suffix] at hm
  simpa [owned, ids] using hm

theorem QueueAt.pop {assign : Nat → Nat} {worker : Nat} {known pending : Finset Nat}
    {queue : Worker} (h : QueueAt assign worker known pending queue)
    (hi : queue.next.val < queue.facts.val.length) (next : Usize)
    (hn : next.val = queue.next.val + 1) :
    QueueAt assign worker known (pending.erase queue.facts.val[queue.next.val].val)
      {queue with next} := by
  have hp : queue.next.val < (ids queue).length := by simpa [ids] using hi
  have hs := List.drop_eq_getElem_cons hp
  have hnodup := h.distinct.sublist (List.drop_sublist queue.next.val (ids queue))
  rw [hs] at hnodup
  refine ⟨by change next.val ≤ queue.facts.val.length; omega,
    h.distinct, h.history, ?_⟩
  have ht := h.suffix
  rw [hs, List.toFinset_cons] at ht
  rw [owned_erase, ← ht]
  have hv : (ids queue)[queue.next.val] = queue.facts.val[queue.next.val].val := by simp [ids]
  rw [← hv]
  change ((ids queue).drop next.val).toFinset =
    (insert (ids queue)[queue.next.val] ((ids queue).drop (queue.next.val + 1)).toFinset).erase
      ((ids queue)[queue.next.val])
  rw [hn, Finset.erase_insert (by simpa using (List.nodup_cons.mp hnodup).1)]

structure Inv (state : Coordinator) : Prop where
  rules : RulesAt state.rules.val state.workers.val.length
  phaseLength : state.phases.val.length = state.rules.val.length
  queues : ∀ i (hi : i < state.workers.val.length),
    QueueAt (owner state.rules.val) i (model state.phases.val).known
      (model state.phases.val).pending state.workers.val[i]
  pending : state.pending.val = (model state.phases.val).pending.card
  inFlight : state.in_flight.val = (model state.phases.val).inFlight.card

private theorem known_subset (phases : List Phase) :
    (model phases).known ⊆ Finset.range phases.length :=
  Finset.union_subset (factsIn_subset phases _) (factsIn_subset phases _)

private theorem known_disjoint_flight (phases : List Phase) :
    Disjoint (model phases).known (model phases).inFlight := by
  apply Finset.disjoint_left.mpr
  intro i hk hf
  rcases Finset.mem_union.mp hk with hp | he
  · exact Finset.disjoint_left.mp (factsIn_disjoint phases (by decide : Phase.Pending ≠ .InFlight)) hp hf
  · exact Finset.disjoint_left.mp (factsIn_disjoint phases (by decide : Phase.Expanded ≠ .InFlight)) he hf

private theorem phase_notIn {phases : List Phase} {fact : Nat} {before after : Phase}
    (h : phases[fact]? = some before) (hne : before ≠ after) : fact ∉ factsIn phases after := by
  intro he
  exact hne (Option.some.inj (h.symm.trans (mem_factsIn.mp he)))

private theorem phase_inFlight {phases : List Phase} {fact : Nat}
    (h : phases[fact]? = some .Unseen) :
    model (phases.set fact .InFlight) =
      ⟨(model phases).known, (model phases).expanded, insert fact (model phases).inFlight⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  have hp := phase_notIn h (by decide : Phase.Unseen ≠ .Pending)
  have he := phase_notIn h (by decide : Phase.Unseen ≠ .Expanded)
  simp [model, factsIn_set phases fact hi, Finset.erase_eq_of_notMem hp, Finset.erase_eq_of_notMem he]

private theorem phase_published {phases : List Phase} {fact : Nat}
    (h : phases[fact]? = some .InFlight) :
    model (phases.set fact .Pending) =
      ⟨insert fact (model phases).known, (model phases).expanded, (model phases).inFlight.erase fact⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  have he := phase_notIn h (by decide : Phase.InFlight ≠ .Expanded)
  simp [model, factsIn_set phases fact hi, Finset.erase_eq_of_notMem he, Finset.insert_union]

private theorem phase_expanded {phases : List Phase} {fact : Nat}
    (h : phases[fact]? = some .Pending) :
    model (phases.set fact .Expanded) =
      ⟨(model phases).known, insert fact (model phases).expanded, (model phases).inFlight⟩ := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  have hf := phase_notIn h (by decide : Phase.Pending ≠ .InFlight)
  have hm : fact ∈ factsIn phases .Pending := mem_factsIn.mpr h
  have hknown : (factsIn phases .Pending).erase fact ∪ insert fact (factsIn phases .Expanded) =
      factsIn phases .Pending ∪ factsIn phases .Expanded := by
    ext i
    by_cases he : i = fact
    · subst i
      simp [hm]
    · simp [he]
  simp [model, factsIn_set phases fact hi, Finset.erase_eq_of_notMem hf, hknown]

private theorem targetIds_push (row : List Usize) (fact : Usize) :
    targetIds (row ++ [fact]) = insert fact.val (targetIds row) := by
  ext i
  simp [targetIds, List.toFinset_append, eq_comm]

structure Sent (before after : List Phase) (targets : List Usize) (count : Nat) : Prop where
  length : after.length = before.length
  known : (model after).known = (model before).known
  expanded : (model after).expanded = (model before).expanded
  flight : (model after).inFlight = (model before).inFlight ∪ (targetIds targets \ (model before).known)
  count : (model after).inFlight.card = (model before).inFlight.card + count

private theorem Sent.empty (phases : List Phase) : Sent phases phases [] 0 :=
  ⟨rfl, rfl, rfl, by simp [targetIds], by simp⟩

private theorem flight_insert (known flight batch : Finset Nat) (fact : Nat) :
    flight ∪ (insert fact batch \ known) =
      if fact ∈ known then flight ∪ (batch \ known) else insert fact (flight ∪ (batch \ known)) := by
  ext i
  by_cases hf : fact ∈ known <;> by_cases he : i = fact <;> simp [hf, he]

private theorem Sent.skip {before after : List Phase} {targets : List Usize} {count : Nat}
    (h : Sent before after targets count) (fact : Usize) (tag : Phase)
    (ht : after[fact.val]? = some tag) (hn : tag ≠ .Unseen) :
    Sent before after (targets ++ [fact]) count := by
  refine ⟨h.length, h.known, h.expanded, ?_, h.count⟩
  rw [targetIds_push, flight_insert]
  have hm := mem_factsIn.mpr ht
  cases tag with
  | Unseen => exact (hn rfl).elim
  | Pending =>
    have hk : fact.val ∈ (model before).known := h.known ▸ Finset.mem_union_left _ hm
    rw [ite_eq_left hk]
    exact h.flight
  | Expanded =>
    have hk : fact.val ∈ (model before).known := h.known ▸ Finset.mem_union_right _ hm
    rw [ite_eq_left hk]
    exact h.flight
  | InFlight =>
    by_cases he : fact.val ∈ (model before).known
    · rw [ite_eq_left he]
      exact h.flight
    · rw [ite_eq_right he, ← h.flight]
      exact (Finset.insert_eq_of_mem hm).symm

private theorem Sent.send {before after : List Phase} {targets : List Usize} {count : Nat}
    (h : Sent before after targets count) (fact : Usize)
    (ht : after[fact.val]? = some .Unseen) :
    Sent before (after.set fact.val .InFlight) (targets ++ [fact]) (count + 1) := by
  have hf : fact.val ∉ (model after).inFlight :=
    phase_notIn ht (by decide : Phase.Unseen ≠ .InFlight)
  have hk : fact.val ∉ (model before).known := by
    rw [← h.known]
    intro hm
    rcases Finset.mem_union.mp hm with hp | he
    · exact phase_notIn ht (by decide : Phase.Unseen ≠ .Pending) hp
    · exact phase_notIn ht (by decide : Phase.Unseen ≠ .Expanded) he
  refine ⟨by simp [h.length], ?_, ?_, ?_, ?_⟩
  · rw [phase_inFlight ht]
    exact h.known
  · rw [phase_inFlight ht]
    exact h.expanded
  · rw [phase_inFlight ht, targetIds_push, flight_insert, ite_eq_right hk, h.flight]
  · rw [phase_inFlight ht]
    simp only [Finset.card_insert_of_notMem hf, h.count, Nat.add_assoc]

private theorem send_insert_spec (phases : Vec Phase) (target count : Usize)
    (hpos : target.val < phases.val.length) (hroom : count.val + 1 ≤ Usize.max) :
    (do
      let (_, put) ← phases.index_mut_usize target
      let next ← count + 1#usize
      ok (put .InFlight, next)) ⦃ out fresh =>
        out.val = phases.val.set target.val .InFlight ∧ fresh.val = count.val + 1 ⦄ := by
  step with Vec.index_mut_usize_spec phases target hpos as ⟨_, put, _, hput⟩
  step with Usize.add_spec (x := count) (y := 1#usize) hroom as ⟨fresh, hf⟩
  exact ⟨by rw [hput, Vec.set_val_eq], hf⟩

private theorem send_spec (row : Slice Usize) (phases : Vec Phase)
    (bounds : ∀ fact ∈ row.val, fact.val < phases.val.length) :
    parallel_closure.send row phases ⦃ count out =>
      Sent phases.val out.val row.val count.val ∧ count.val ≤ row.val.length ⦄ := by
  unfold parallel_closure.send parallel_closure.send_loop
  apply loop.spec_decr_nat (fun (_, _, i) => row.val.length - i.val)
    (fun (out, count, i) => i.val ≤ row.val.length ∧ count.val ≤ i.val ∧
      Sent phases.val out.val (row.val.take i.val) count.val)
  · intro (out, count, i) ⟨hi, hcount, hs⟩
    unfold parallel_closure.send_loop.body
    dsimp only
    split
    · rename_i hlt
      have hpos : i.val < row.val.length := by scalar_tac
      step with Slice.index_usize_spec row i hpos as ⟨target, htarget⟩
      have hti : target.val < out.val.length := by
        rw [hs.length]
        exact bounds _ (htarget ▸ List.getElem_mem hpos)
      step with Vec.index_usize_spec out target hti as ⟨tag, htag⟩
      have ht : out.val[target.val]? = some tag := by
        rw [List.getElem?_eq_getElem hti, ← htag]
      have htake : row.val.take (i.val + 1) = row.val.take i.val ++ [target] := by
        rw [List.take_succ_eq_append_getElem hpos, ← htarget]
      have ih : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
      cases tag with
      | Unseen =>
        change WP.spec (Aeneas.Std.bind
          (do let (_, put) ← out.index_mut_usize target
              let fresh ← count + 1#usize
              ok (put .InFlight, fresh))
          (fun (changed, fresh) => do
            let next ← i + 1#usize
            ok (cont (changed, fresh, next)))) _
        apply WP.spec_bind (send_insert_spec out target count hti (by scalar_tac))
        intro (changed, fresh) ⟨hchanged, hf⟩
        step with Usize.add_spec (x := i) (y := 1#usize) ih as ⟨next, hn⟩
        change next.val = i.val + 1 at hn
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hchanged, hn, htake, hf]
        exact hs.send target ht
      | InFlight =>
        step with Usize.add_spec (x := i) (y := 1#usize) ih as ⟨next, hn⟩
        change next.val = i.val + 1 at hn
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hn, htake]
        exact hs.skip target .InFlight ht (by decide)
      | Pending =>
        step with Usize.add_spec (x := i) (y := 1#usize) ih as ⟨next, hn⟩
        change next.val = i.val + 1 at hn
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hn, htake]
        exact hs.skip target .Pending ht (by decide)
      | Expanded =>
        step with Usize.add_spec (x := i) (y := 1#usize) ih as ⟨next, hn⟩
        change next.val = i.val + 1 at hn
        refine ⟨by omega, by omega, ?_, by omega⟩
        rw [hn, htake]
        exact hs.skip target .Expanded ht (by decide)
    · rename_i hge
      have hlast : i.val = row.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨by simpa [hlast] using hs, hcount.trans hi⟩
  · exact ⟨Nat.zero_le _, le_rfl, Sent.empty _⟩

private theorem enqueue_spec (workers : Vec Worker) (owner fact : Usize)
    (ho : owner.val < workers.val.length)
    (hroom : workers.val[owner.val].facts.val.length < Usize.max) :
    parallel_closure.enqueue workers owner fact ⦃ out =>
      ∃ queue, queue.val = workers.val[owner.val].facts.val ++ [fact] ∧
        out.val = workers.val.set owner.val {workers.val[owner.val] with facts := queue} ⦄ := by
  unfold parallel_closure.enqueue
  step with Vec.index_mut_usize_spec workers owner ho as ⟨state, put, hs, hput⟩
  step with Vec.push_spec state.facts fact (by rwa [hs]) as ⟨queue, hq⟩
  refine ⟨queue, by rwa [hs] at hq, ?_⟩
  rw [hput, Vec.set_val_eq, hs]

theorem completion_spec (state : Coordinator) (h : Inv state) :
    state.is_complete ⦃ result => result = (model state.phases.val).complete ⦄ := by
  unfold parallel_closure.Coordinator.is_complete
  split
  · rename_i hp
    have hep : (model state.phases.val).pending = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [← h.pending, hp]
      rfl
    have hm : (state.in_flight = 0#usize) ↔ (model state.phases.val).inFlight = ∅ := by
      rw [← Finset.card_eq_zero, ← h.inFlight]
      exact ⟨fun eq => by rw [eq]; rfl, fun hz => UScalar.eq_of_val_eq hz⟩
    simp [WP.spec_ok, RwLog.Optimized.ParallelClosure.State.complete, hep, hm]
  · rename_i hp
    have hep : (model state.phases.val).pending ≠ ∅ := by
      intro he
      apply hp
      apply UScalar.eq_of_val_eq
      simp [h.pending, he]
    rw [model_pending] at hep
    simp [WP.spec_ok, RwLog.Optimized.ParallelClosure.State.complete, hep]

theorem outstanding_spec (state : Coordinator) (h : Inv state) :
    state.outstanding ⦃ count => count.val = (model state.phases.val).inFlight.card ⦄ := by
  unfold parallel_closure.Coordinator.outstanding
  exact (WP.spec_ok _).mpr h.inFlight

theorem ready_spec (state : Coordinator) (worker : Usize) :
    state.ready worker ⦃ result =>
      result = ((state.workers.val[worker.val]?).bind fun queue => queue.facts.val[queue.next.val]?) ⦄ := by
  unfold parallel_closure.Coordinator.ready
  dsimp only
  split
  · rename_i hge
    have ho : state.workers.val.length ≤ worker.val := by scalar_tac
    simp [WP.spec_ok, List.getElem?_eq_none ho]
  · rename_i hlt
    have ho : worker.val < state.workers.val.length := by scalar_tac
    step with Vec.index_usize_spec state.workers worker ho as ⟨queue, hq⟩
    have he : state.workers.val[worker.val]? = some queue := by rw [List.getElem?_eq_getElem ho, hq]
    split
    · rename_i hi
      have hp : queue.next.val < queue.facts.val.length := by scalar_tac
      step with Vec.index_usize_spec queue.facts queue.next hp as ⟨fact, hf⟩
      simp [he, List.getElem?_eq_getElem hp, hf]
    · rename_i hl
      have hp : queue.facts.val.length ≤ queue.next.val := by scalar_tac
      simp [WP.spec_ok, he, List.getElem?_eq_none hp]

theorem published_spec (state : Coordinator) (fact : Usize) :
    state.published fact ⦃ result => result = true ↔ fact.val ∈ (model state.phases.val).known ⦄ := by
  unfold parallel_closure.Coordinator.published
  dsimp only
  split
  · rename_i hge
    have hi : state.phases.val.length ≤ fact.val := by scalar_tac
    simp [WP.spec_ok, model, List.getElem?_eq_none hi]
  · rename_i hlt
    have hi : fact.val < state.phases.val.length := by scalar_tac
    step with Vec.index_usize_spec state.phases fact hi as ⟨p, hp⟩
    have ht : state.phases.val[fact.val]? = some p := by rw [List.getElem?_eq_getElem hi, hp]
    cases p <;> simp [WP.spec_ok, model, ht]

def QueuesAt (assign : Nat → Nat) (known pending : Finset Nat) (workers : Vec Worker) : Prop :=
  ∀ i (hi : i < workers.val.length), QueueAt assign i known pending workers.val[i]

private theorem QueuesAt.push {assign : Nat → Nat} {known pending : Finset Nat} {workers : Vec Worker}
    (h : QueuesAt assign known pending workers) (worker fact : Usize)
    (hi : worker.val < workers.val.length) (hnew : fact.val ∉ known)
    (ho : assign fact.val = worker.val) (facts : Vec Usize)
    (hf : facts.val = workers.val[worker.val].facts.val ++ [fact])
    (out : Vec Worker)
    (hout : out.val = workers.val.set worker.val {workers.val[worker.val] with facts}) :
    QueuesAt assign (insert fact.val known) (insert fact.val pending) out := by
  intro w hw
  have hpos : w < workers.val.length := by simpa [hout] using hw
  by_cases he : worker.val = w
  · subst w
    simp only [hout, List.getElem_set_self]
    exact (h _ hi).push fact hnew ho facts hf
  · have hn : assign fact.val ≠ w := by rwa [ho]
    simp only [hout, List.getElem_set_ne he]
    exact ⟨(h _ hpos).bounds, (h _ hpos).distinct,
      by rw [owned_insert_other _ hn]; exact (h _ hpos).history,
      by rw [owned_insert_other _ hn]; exact (h _ hpos).suffix⟩

private theorem QueuesAt.pop {assign : Nat → Nat} {known pending : Finset Nat} {workers : Vec Worker}
    (h : QueuesAt assign known pending workers) (worker : Usize)
    (hi : worker.val < workers.val.length)
    (hactive : workers.val[worker.val].next.val < workers.val[worker.val].facts.val.length)
    (fact next : Usize)
    (hfact : fact = workers.val[worker.val].facts.val[workers.val[worker.val].next.val])
    (hn : next.val = workers.val[worker.val].next.val + 1)
    (out : Vec Worker)
    (hout : out.val = workers.val.set worker.val {workers.val[worker.val] with next}) :
    QueuesAt assign known (pending.erase fact.val) out := by
  have ho : assign fact.val = worker.val := by rw [hfact]; exact ((h _ hi).head hactive).2
  intro w hw
  have hpos : w < workers.val.length := by simpa [hout] using hw
  by_cases he : worker.val = w
  · subst w
    simp only [hout, List.getElem_set_self]
    rw [hfact]
    exact (h _ hi).pop hactive next hn
  · have hne : assign fact.val ≠ w := by rwa [ho]
    simp only [hout, List.getElem_set_ne he]
    exact ⟨(h _ hpos).bounds, (h _ hpos).distinct, (h _ hpos).history,
      by rw [owned_erase_other _ hne]; exact (h _ hpos).suffix⟩

private theorem QueueAt.length_le {assign : Nat → Nat} {worker : Nat} {known pending : Finset Nat}
    {queue : Worker} (h : QueueAt assign worker known pending queue) :
    queue.facts.val.length ≤ known.card := by
  have hcard := List.toFinset_card_of_nodup h.distinct
  rw [h.history] at hcard
  rw [show queue.facts.val.length = (ids queue).length by simp [ids], ← hcard]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem published_pending (s : RwLog.Optimized.ParallelClosure.State Nat) {f : Nat}
    (he : f ∉ s.expanded) :
    (⟨insert f s.known, s.expanded, s.inFlight.erase f⟩ :
      RwLog.Optimized.ParallelClosure.State Nat).pending = insert f s.pending := by
  ext i
  by_cases he : i = f
  · subst i
    simp [RwLog.Optimized.ParallelClosure.State.pending, he]
  · simp [RwLog.Optimized.ParallelClosure.State.pending, he]

private theorem expanded_pending (s : RwLog.Optimized.ParallelClosure.State Nat) (f : Nat)
    (inFlight : Finset Nat) :
    (⟨s.known, insert f s.expanded, inFlight⟩ :
      RwLog.Optimized.ParallelClosure.State Nat).pending = s.pending.erase f := by
  ext i
  simp only [RwLog.Optimized.ParallelClosure.State.pending, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_erase]
  tauto

abbrev snapshot (state : Coordinator) := model state.phases.val

def actionOf : parallel_closure.Event → Option (RwLog.Optimized.ParallelClosure.Action Nat)
  | .Expanded fact _ _ => some (.expand fact.val)
  | .Published fact _ => some (.deliver fact.val)
  | _ => none

def compatible (state : Coordinator) :
    parallel_closure.Action → parallel_closure.Event → Prop
  | .Expand worker, .Expanded fact scanned sent =>
    owner state.rules.val fact.val = worker.val ∧
      scanned.val = (targets state.rules.val fact.val).length ∧ sent.val ≤ scanned.val
  | .Expand _, .InvalidWorker | .Expand _, .WorkerIdle => True
  | .Deliver requested, .Published fact worker =>
    requested = fact ∧ owner state.rules.val fact.val = worker.val
  | .Deliver _, .InvalidFact | .Deliver _, .NotInFlight => True
  | _, _ => False

structure StepAt (state after : Coordinator) (request : parallel_closure.Action)
    (event : parallel_closure.Event) : Prop where
  invariant : Inv after
  graph : after.rules = state.rules
  workerCount : after.workers.val.length = state.workers.val.length
  request : compatible state request event
  refinement : match actionOf event with
    | some action => RwLog.Optimized.ParallelClosure.advance (outgoing state.rules.val) (snapshot state)
        action = some (snapshot after)
    | none => after = state
  deliveryCharge : match event with
    | .Expanded _ _ sent => after.in_flight.val = state.in_flight.val + sent.val
    | .Published _ _ => after.in_flight.val + 1 = state.in_flight.val
    | _ => after.in_flight = state.in_flight

private theorem rejected {state : Coordinator} {request : parallel_closure.Action}
    {event : parallel_closure.Event} (h : Inv state) (he : compatible state request event)
    (ha : actionOf event = none) :
    StepAt state state request event := by
  refine ⟨h, rfl, rfl, he, by simp [ha], ?_⟩
  cases event <;> simp [actionOf] at ha ⊢

private theorem skipped_delivery (state : Coordinator) (fact : Usize) (h : Inv state) :
    StepAt state state (.Deliver fact) .NotInFlight :=
  rejected h trivial rfl

private theorem publish_step (state : Coordinator) (h : Inv state) (fact worker : Usize)
    (hflight : state.phases.val[fact.val]? = some .InFlight)
    (hw : worker.val < state.workers.val.length)
    (howner : owner state.rules.val fact.val = worker.val)
    (nextPhases : Vec Phase) (hp : nextPhases.val = state.phases.val.set fact.val .Pending)
    (nextWorkers : Vec Worker) (facts : Vec Usize)
    (hfacts : facts.val = state.workers.val[worker.val].facts.val ++ [fact])
    (hworkers : nextWorkers.val =
      state.workers.val.set worker.val {state.workers.val[worker.val] with facts})
    (np nf : Usize) (hnp : np.val = state.pending.val + 1) (hnf : nf.val + 1 = state.in_flight.val) :
    StepAt state {state with phases := nextPhases, workers := nextWorkers, pending := np, in_flight := nf}
      (.Deliver fact) (.Published fact worker) := by
  have hs : fact.val ∈ (snapshot state).inFlight := mem_factsIn.mpr hflight
  have hnew : fact.val ∉ (snapshot state).known :=
    fun he => Finset.disjoint_left.mp (known_disjoint_flight _) he hs
  have hne : fact.val ∉ (snapshot state).expanded :=
    phase_notIn hflight (by decide : Phase.InFlight ≠ .Expanded)
  have hpend : fact.val ∉ (snapshot state).pending := by
    rw [RwLog.Optimized.ParallelClosure.State.pending]
    exact fun hm => hnew (Finset.mem_sdiff.mp hm).1
  have hwl : nextWorkers.val.length = state.workers.val.length := by simp [hworkers]
  have hmdl := phase_published hflight
  rw [← hp] at hmdl
  have hpending : (model nextPhases.val).pending = insert fact.val (snapshot state).pending := by
    rw [hmdl]
    exact published_pending _ hne
  refine ⟨?_, rfl, hwl, ⟨rfl, howner⟩, ?_, hnf⟩
  · refine ⟨by simpa [hwl] using h.rules, by simpa [hp] using h.phaseLength,
      ?_, ?_, ?_⟩
    · change QueuesAt (owner state.rules.val) (model nextPhases.val).known
        (model nextPhases.val).pending nextWorkers
      have hk : (model nextPhases.val).known = insert fact.val (snapshot state).known :=
        congrArg RwLog.Optimized.ParallelClosure.State.known hmdl
      rw [hk, hpending]
      exact QueuesAt.push h.queues worker fact hw hnew howner facts hfacts nextWorkers hworkers
    · change np.val = (model nextPhases.val).pending.card
      rw [hpending, Finset.card_insert_of_notMem hpend, hnp, h.pending]
    · change nf.val = (model nextPhases.val).inFlight.card
      rw [hmdl, Finset.card_erase_of_mem hs]
      have hm : state.in_flight.val = (snapshot state).inFlight.card := h.inFlight
      omega
  · change RwLog.Optimized.ParallelClosure.advance (outgoing state.rules.val) (snapshot state)
      (.deliver fact.val) = some (model nextPhases.val)
    simp [RwLog.Optimized.ParallelClosure.advance, hs, hmdl]

private theorem deliver_spec (state : Coordinator) (fact : Usize) (h : Inv state) :
    state.deliver fact ⦃ event next => StepAt state next (.Deliver fact) event ⦄ := by
  unfold parallel_closure.Coordinator.deliver
  dsimp only
  split
  · rw [WP.spec_ok]
    exact rejected h trivial rfl
  · rename_i hlt
    have hi : fact.val < state.phases.val.length := by scalar_tac
    step with Vec.index_usize_spec state.phases fact hi as ⟨p, hp⟩
    cases p with
    | Unseen => exact (WP.spec_ok _).mpr (skipped_delivery state fact h)
    | Pending => exact (WP.spec_ok _).mpr (skipped_delivery state fact h)
    | Expanded => exact (WP.spec_ok _).mpr (skipped_delivery state fact h)
    | InFlight =>
      have htag : state.phases.val[fact.val]? = some .InFlight := by
        rw [List.getElem?_eq_getElem hi, ← hp]
      have hfact : fact.val < state.rules.val.length := by rwa [← h.phaseLength]
      step with Vec.index_usize_spec state.rules fact hfact as ⟨rule, hrule⟩
      have hrow := h.rules rule (hrule ▸ List.getElem_mem hfact)
      have howner : owner state.rules.val fact.val = rule.owner.val := by
        simp [owner, List.getElem?_eq_getElem hfact, ← hrule]
      have hmk := mem_factsIn.mpr htag
      have hn : fact.val ∉ (snapshot state).known :=
        fun he => Finset.disjoint_left.mp (known_disjoint_flight _) he hmk
      have hcarrier : (insert fact.val (snapshot state).known).card ≤ state.phases.val.length := by
        rw [← Finset.card_range state.phases.val.length]
        exact Finset.card_le_card (Finset.insert_subset (Finset.mem_range.mpr hi) (known_subset _))
      rw [Finset.card_insert_of_notMem hn] at hcarrier
      have hmax : state.phases.val.length ≤ Usize.max := by scalar_tac
      have hq := (h.queues _ hrow.1).length_le
      change _ ≤ (snapshot state).known.card at hq
      have hspace : state.workers.val[rule.owner.val].facts.val.length < Usize.max := by omega
      have hpend : state.pending.val ≤ (snapshot state).known.card := by
        rw [h.pending]
        exact Finset.card_le_card Finset.sdiff_subset
      have hmsg : 0 < state.in_flight.val := by
        rw [h.inFlight]
        exact Finset.card_pos.mpr ⟨fact.val, hmk⟩
      step with enqueue_spec state.workers rule.owner fact hrow.1 hspace as ⟨outWorkers, newFacts, hf, hs⟩
      step with Vec.index_mut_usize_spec state.phases fact hi as ⟨_, write, _, hw⟩
      step with Usize.sub_spec (x := state.in_flight) (y := 1#usize)
        (by change 1 ≤ state.in_flight.val; omega) as ⟨outFlight, hnf, _⟩
      step with Usize.add_spec (x := state.pending) (y := 1#usize)
        (by change state.pending.val + 1 ≤ Usize.max; omega) as ⟨outPending, hnp⟩
      refine publish_step state h fact rule.owner htag hrow.1 howner (write .Pending) ?_
        outWorkers newFacts hf hs outPending outFlight hnp ?_
      · rw [hw, Vec.set_val_eq]
      · change outFlight.val = state.in_flight.val - 1 at hnf
        omega

private theorem expand_step (state : Coordinator) (h : Inv state) (worker fact scanned sent : Usize)
    (hw : worker.val < state.workers.val.length)
    (ready : state.workers.val[worker.val].next.val < state.workers.val[worker.val].facts.val.length)
    (head : fact = state.workers.val[worker.val].facts.val[state.workers.val[worker.val].next.val])
    (sentPhases : Vec Phase)
    (messages : Sent state.phases.val sentPhases.val (targets state.rules.val fact.val) sent.val)
    (charge : scanned.val = (targets state.rules.val fact.val).length) (sentBound : sent.val ≤ scanned.val)
    (nextPhases : Vec Phase) (phaseSet : nextPhases.val = sentPhases.val.set fact.val .Expanded)
    (next : Usize) (nextPos : next.val = state.workers.val[worker.val].next.val + 1)
    (nextWorkers : Vec Worker)
    (workerSet : nextWorkers.val = state.workers.val.set worker.val {state.workers.val[worker.val] with next})
    (nextPending nextFlight : Usize)
    (pendingCount : nextPending.val + 1 = state.pending.val)
    (flightCount : nextFlight.val = state.in_flight.val + sent.val) :
    StepAt state {state with
      phases := nextPhases
      workers := nextWorkers
      pending := nextPending
      in_flight := nextFlight}
      (.Expand worker) (.Expanded fact scanned sent) := by
  have hhead := (h.queues _ hw).head ready
  rw [← head] at hhead
  have hsp : (model sentPhases.val).pending = (snapshot state).pending := by
    unfold RwLog.Optimized.ParallelClosure.State.pending
    rw [messages.known, messages.expanded]
  have hh : fact.val ∈ (model sentPhases.val).pending := hsp ▸ hhead.1
  rw [model_pending] at hh
  have htemp := phase_expanded (mem_factsIn.mp hh)
  rw [← phaseSet, messages.known, messages.expanded, messages.flight] at htemp
  have hknown : (model nextPhases.val).known = (snapshot state).known := by rw [htemp]
  have hpend : (model nextPhases.val).pending = (snapshot state).pending.erase fact.val := by
    rw [htemp]
    exact expanded_pending _ _ _
  have hwl : nextWorkers.val.length = state.workers.val.length := by simp [workerSet]
  refine ⟨?_, rfl, hwl, ⟨hhead.2, charge, sentBound⟩, ?_, flightCount⟩
  · refine ⟨by simpa [hwl] using h.rules, by simpa [phaseSet, messages.length] using h.phaseLength,
      ?_, ?_, ?_⟩
    · change QueuesAt (owner state.rules.val) (model nextPhases.val).known
        (model nextPhases.val).pending nextWorkers
      rw [hknown, hpend]
      exact QueuesAt.pop h.queues worker hw ready fact next head nextPos nextWorkers workerSet
    · change nextPending.val = (model nextPhases.val).pending.card
      rw [hpend, Finset.card_erase_of_mem hhead.1]
      have hm := h.pending
      omega
    · change nextFlight.val = (model nextPhases.val).inFlight.card
      have he : (model nextPhases.val).inFlight = (model sentPhases.val).inFlight := by
        rw [htemp, messages.flight]
      rw [he, messages.count, flightCount, h.inFlight]
  · change RwLog.Optimized.ParallelClosure.advance (outgoing state.rules.val) (snapshot state)
      (.expand fact.val) = some (model nextPhases.val)
    have hmem := hhead.1
    rw [model_pending, mem_factsIn] at hmem
    simp [RwLog.Optimized.ParallelClosure.advance, hmem, htemp, outgoing]

private theorem expand_spec (state : Coordinator) (worker : Usize) (h : Inv state) :
    state.expand worker ⦃ event next => StepAt state next (.Expand worker) event ⦄ := by
  unfold parallel_closure.Coordinator.expand
  dsimp only
  split
  · rw [WP.spec_ok]
    exact rejected h trivial rfl
  · rename_i hlt
    have hw : worker.val < state.workers.val.length := by scalar_tac
    step with Vec.index_mut_usize_spec state.workers worker hw as ⟨queue, write, hq, hwrite⟩
    split
    · have he : state.workers.set worker state.workers.val[worker.val] = state.workers :=
        Vec.set_getElem_eq Worker state.workers worker hw
      rw [WP.spec_ok, hwrite, hq, he]
      exact rejected h trivial rfl
    · rename_i hready
      have hqready : queue.next.val < queue.facts.val.length := by scalar_tac
      have hready' : state.workers.val[worker.val].next.val <
          state.workers.val[worker.val].facts.val.length := by rwa [← hq]
      step with Vec.index_usize_spec queue.facts queue.next hqready as ⟨fact, hf⟩
      have hhead := (h.queues _ hw).head hready'
      have hf' : fact = state.workers.val[worker.val].facts.val[state.workers.val[worker.val].next.val] := by
        simpa only [hq] using hf
      rw [← hf'] at hhead
      have hfact : fact.val < state.phases.val.length :=
        Finset.mem_range.mp (known_subset _ (Finset.mem_sdiff.mp hhead.1).1)
      have hrule : fact.val < state.rules.val.length := by rwa [← h.phaseLength]
      step with Vec.index_usize_spec state.rules fact hrule as ⟨rule, he⟩
      have hrows := (h.rules rule (he ▸ List.getElem_mem hrule)).2
      have hr : rule.consequences.deref.val = targets state.rules.val fact.val := by
        simp [targets, List.getElem?_eq_getElem hrule, ← he, Vec.deref]
      step with send_spec rule.consequences.deref state.phases
        (by simpa [Vec.deref, h.phaseLength] using hrows) as ⟨sent, sentPhases, hs, hsent⟩
      have hsentBound : sent.val ≤ rule.consequences.len.val := by simpa [Vec.deref] using hsent
      rw [hr] at hs
      have hcount := Finset.card_le_card (factsIn_subset sentPhases.val .InFlight)
      have hcap : state.phases.val.length ≤ Usize.max := by scalar_tac
      have hspace : state.in_flight.val + sent.val ≤ Usize.max := by
        change (model sentPhases.val).inFlight.card ≤ _ at hcount
        rw [hs.count, ← h.inFlight, Finset.card_range, hs.length] at hcount
        omega
      have hpos : 0 < state.pending.val := by
        rw [h.pending]
        exact Finset.card_pos.mpr ⟨fact.val, hhead.1⟩
      step with Usize.add_spec (x := state.in_flight) (y := sent) hspace as ⟨outFlight, hflight⟩
      step with Vec.index_mut_usize_spec sentPhases fact
        (by change fact.val < sentPhases.val.length; rwa [hs.length])
        as ⟨_, setPhase, _, hsetPhase⟩
      step with Usize.add_spec (x := queue.next) (y := 1#usize) (by scalar_tac) as ⟨outPos, hposEq⟩
      step with Usize.sub_spec (x := state.pending) (y := 1#usize)
        (by change 1 ≤ state.pending.val; omega) as ⟨outPending, hpend, _⟩
      refine expand_step state h worker fact rule.consequences.len sent hw hready'
         hf' sentPhases hs ?_ hsentBound (setPhase .Expanded) ?_ outPos ?_
         (write {queue with next := outPos}) ?_ outPending outFlight ?_ hflight
      · simpa [Vec.deref] using congrArg List.length hr
      · rw [hsetPhase, Vec.set_val_eq]
      · change outPos.val = queue.next.val + 1 at hposEq
        rwa [hq] at hposEq
      · rw [hwrite, Vec.set_val_eq, hq]
      · change outPending.val = state.pending.val - 1 at hpend
        omega

theorem apply_spec (state : Coordinator) (request : parallel_closure.Action) (h : Inv state) :
    state.apply request ⦃ event next => StepAt state next request event ⦄ := by
  cases request with
  | Expand worker => exact expand_spec state worker h
  | Deliver fact => exact deliver_spec state fact h

section Interleavings

open RwLog.Optimized
open RwLog.Optimized.ParallelClosure (Invariant advance run complete_exact)

def logicalActions (events : List parallel_closure.Event) :
    List (RwLog.Optimized.ParallelClosure.Action Nat) :=
  events.filterMap actionOf

/-- One explicit coordinator trace, including unsuccessful polls. -/
inductive Interleaving : Coordinator → List parallel_closure.Action →
    List parallel_closure.Event → Coordinator → Prop where
  | stop (state : Coordinator) : Interleaving state [] [] state
  | step {state next final : Coordinator} {request : parallel_closure.Action}
      {requests : List parallel_closure.Action} {event : parallel_closure.Event}
      {events : List parallel_closure.Event}
      (hstep : state.apply request = ok (event, next))
      (rest : Interleaving next requests events final) :
      Interleaving state (request :: requests) (event :: events) final

theorem Interleaving.refines {state final : Coordinator} {requests : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving state requests events final) (h : Inv state) :
    Inv final ∧ final.rules = state.rules ∧ final.workers.val.length = state.workers.val.length ∧
      run (outgoing state.rules.val) (snapshot state) (logicalActions events) = some (snapshot final) := by
  induction trace with
  | stop state => exact ⟨h, rfl, rfl, rfl⟩
  | @step state next final request requests event events hstep hrest ih =>
    have hp := apply_spec state request h
    rw [hstep, WP.spec_ok] at hp
    have ht : StepAt state next request event := hp
    obtain ⟨hv, hg, hw, hr⟩ := ih ht.invariant
    rw [ht.graph] at hr
    refine ⟨hv, hg.trans ht.graph, hw.trans ht.workerCount, ?_⟩
    cases he : actionOf event with
    | none =>
      have eq := ht.refinement
      rw [he] at eq
      subst next
      simpa [logicalActions, List.filterMap_cons, he] using hr
    | some action =>
      have hs := ht.refinement
      rw [he] at hs
      change advance (outgoing state.rules.val) (snapshot state) action = some (snapshot next) at hs
      rw [logicalActions, List.filterMap_cons, he, run, hs]
      exact hr

theorem Interleaving.publication_exact
    {state final : Coordinator} {requests : List parallel_closure.Action}
    {events : List parallel_closure.Event} {seed : Finset Nat}
    (trace : Interleaving state requests events final) (h : Inv state)
    (hstart : Invariant (outgoing state.rules.val) seed (snapshot state))
    (hcomplete : final.is_complete = ok true) (fact : Usize) :
    final.published fact ⦃ result =>
      result = true ↔ SemiNaive.Reach (outgoing state.rules.val) seed fact.val ⦄ := by
  obtain ⟨hv, _, _, hr⟩ := trace.refines h
  have hc := completion_spec final hv
  rw [hcomplete, WP.spec_ok] at hc
  have he := (RwLog.Optimized.ParallelClosure.run_preserves hstart hr).1
  step with published_spec final fact as ⟨result, hp⟩
  exact hp.trans (complete_exact he hc.symm)

theorem delayed_delivery_blocks_completion (state : Coordinator) (h : Inv state)
    (hf : (snapshot state).inFlight.Nonempty) :
    state.is_complete ⦃ result => result = false ⦄ := by
  step with completion_spec state h as ⟨result, hr⟩
  exact hr.trans (RwLog.Optimized.ParallelClosure.open_of_inFlight hf)

private theorem carrier_closed (state : Coordinator) (h : Inv state) {seed : Finset Nat}
    (hs : seed ⊆ Finset.range state.rules.val.length) :
    Table.Closed (SemiNaive.unary (outgoing state.rules.val)) seed (Finset.range state.rules.val.length) := by
  refine ⟨hs, ?_⟩
  intro f hf
  obtain ⟨source, hsource, hnext⟩ := Finset.mem_biUnion.mp hf
  have hi := Finset.mem_range.mp hsource
  unfold outgoing targets at hnext
  rw [List.getElem?_eq_getElem hi] at hnext
  obtain ⟨raw, hm, rfl⟩ := mem_targetIds.mp hnext
  exact Finset.mem_range.mpr ((h.rules _ (List.getElem_mem hi)).2 raw hm)

theorem Interleaving.event_bound
    {state final : Coordinator} {requests : List parallel_closure.Action}
    {events : List parallel_closure.Event} {seed : Finset Nat}
    (trace : Interleaving state requests events final) (h : Inv state)
    (hstart : Invariant (outgoing state.rules.val) seed (snapshot state)) :
    (snapshot state).work + (logicalActions events).length ≤ 2 * state.rules.val.length := by
  have hs : seed ⊆ Finset.range state.rules.val.length := by
    rw [← h.phaseLength]
    exact hstart.seeded.trans (known_subset _)
  have hr := (trace.refines h).2.2.2
  obtain ⟨hv, ht⟩ := RwLog.Optimized.ParallelClosure.run_preserves hstart hr
  have hb := hv.work_le (carrier_closed state h hs)
  rwa [Finset.card_range, ht] at hb

theorem Interleaving.complete_at_event_bound
    {state final : Coordinator} {requests : List parallel_closure.Action}
    {events : List parallel_closure.Event} {seed : Finset Nat}
    (trace : Interleaving state requests events final) (h : Inv state)
    (hstart : Invariant (outgoing state.rules.val) seed (snapshot state))
    (hbudget : 2 * state.rules.val.length ≤ (snapshot state).work + (logicalActions events).length) :
    final.is_complete ⦃ result => result = true ⦄ := by
  have hs : seed ⊆ Finset.range state.rules.val.length := by
    rw [← h.phaseLength]
    exact hstart.seeded.trans (known_subset _)
  obtain ⟨hv, _, _, hr⟩ := trace.refines h
  have hb := RwLog.Optimized.ParallelClosure.complete_of_run_budget hstart
    (carrier_closed state h hs) hr (by simpa using hbudget)
  step with completion_spec final hv as ⟨result, he⟩
  exact he.trans hb

def scanCharge : parallel_closure.Event → Nat
  | .Expanded _ scanned _ => scanned.val
  | _ => 0

def edgeProbes (state : Coordinator) : Nat :=
  ∑ fact ∈ (snapshot state).expanded, (targets state.rules.val fact).length

private theorem StepAt.scan_delta {state after : Coordinator} {request : parallel_closure.Action}
    {event : parallel_closure.Event} (h : StepAt state after request event) :
    edgeProbes after = edgeProbes state + scanCharge event := by
  cases event with
  | Expanded fact scanned sent =>
    cases request with
    | Deliver _ => exact False.elim h.request
    | Expand worker =>
      have hr := h.refinement
      change advance (outgoing state.rules.val) (snapshot state) (.expand fact.val) = some (snapshot after) at hr
      by_cases hm : fact.val ∈ (snapshot state).pending
      · rw [advance, ite_eq_left hm] at hr
        have hc : (snapshot after).expanded = insert fact.val (snapshot state).expanded :=
          congrArg RwLog.Optimized.ParallelClosure.State.expanded (Option.some.inj hr).symm
        simp only [edgeProbes, scanCharge, hc, h.graph, Finset.sum_insert (Finset.mem_sdiff.mp hm).2,
          h.request.2.1, Nat.add_comm]
      · rw [advance, ite_eq_right hm] at hr
        contradiction
  | Published fact owner =>
    have hr := h.refinement
    change advance (outgoing state.rules.val) (snapshot state) (.deliver fact.val) = some (snapshot after) at hr
    by_cases hm : fact.val ∈ (snapshot state).inFlight
    · rw [advance, ite_eq_left hm] at hr
      have he : (snapshot after).expanded = (snapshot state).expanded := by
        rw [← Option.some.inj hr]
      simp [edgeProbes, scanCharge, h.graph, he]
    · simp [advance, hm] at hr
  | InvalidWorker => simp [show after = state from h.refinement, scanCharge]
  | WorkerIdle => simp [show after = state from h.refinement, scanCharge]
  | InvalidFact => simp [show after = state from h.refinement, scanCharge]
  | NotInFlight => simp [show after = state from h.refinement, scanCharge]

/-- The scan count includes duplicate or already known consequences in
every visited adjacency row. Unsuccessful polls scan no adjacency row. -/
theorem Interleaving.scans
    {state final : Coordinator} {requests : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving state requests events final) (h : Inv state) :
    edgeProbes final = edgeProbes state + (events.map scanCharge).sum := by
  induction trace with
  | stop state => simp
  | @step state next final request requests event events hstep hrest ih =>
    have hp := apply_spec state request h
    rw [hstep, WP.spec_ok] at hp
    have ht : StepAt state next request event := hp
    rw [ih ht.invariant, ht.scan_delta, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem Interleaving.scan_bound
    {state final : Coordinator} {requests : List parallel_closure.Action}
    {events : List parallel_closure.Event}
    (trace : Interleaving state requests events final) (h : Inv state) :
    (events.map scanCharge).sum ≤
      ∑ fact ∈ Finset.range state.rules.val.length, (targets state.rules.val fact).length := by
  obtain ⟨hrep, hrules, _, _⟩ := trace.refines h
  have he : (snapshot final).expanded ⊆ Finset.range state.rules.val.length := by
    rw [← hrules, ← hrep.phaseLength]
    exact factsIn_subset _ _
  have hb : edgeProbes final ≤
      ∑ fact ∈ Finset.range state.rules.val.length, (targets state.rules.val fact).length := by
    unfold edgeProbes
    rw [hrules]
    exact Finset.sum_le_sum_of_subset he
  have hs := trace.scans h
  omega

end Interleavings

section Initialization

open RwLog.Optimized.ParallelClosure (initial)

def seedFacts (seeded : List Bool) (count : Nat) : Finset Nat :=
  (Finset.range count).filter fun fact => seeded[fact]? = some true

@[simp] theorem seedFacts_zero (seeded : List Bool) : seedFacts seeded 0 = ∅ := by
  simp [seedFacts]

private theorem seedFacts_next (seeded : List Bool) (fact : Nat) :
    seedFacts seeded (fact + 1) =
      if seeded[fact]? = some true then insert fact (seedFacts seeded fact) else seedFacts seeded fact := by
  simp [seedFacts, Finset.range_add_one, Finset.filter_insert]

private theorem seedFacts_subset (seeded : List Bool) (count : Nat) :
    seedFacts seeded count ⊆ Finset.range count :=
  Finset.filter_subset _ _

private theorem factsIn_append (phases : List Phase) (tag want : Phase) :
    factsIn (phases ++ [tag]) want =
      if tag = want then insert phases.length (factsIn phases want) else factsIn phases want := by
  ext i
  by_cases he : i = phases.length
  · subst i
    by_cases ht : tag = want <;> simp [ht]
  · have hp : (phases ++ [tag])[i]? = phases[i]? := by
      by_cases hi : i < phases.length
      · exact List.getElem?_append_left hi
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hi),
          List.getElem?_eq_none (Nat.le_of_not_gt hi),
          List.getElem?_eq_none (by simp; omega)]
    rw [mem_factsIn, hp]
    by_cases ht : tag = want <;> simp [ht, he]

private theorem seeded_model_next (phases : List Phase) (seeds : Finset Nat)
    (h : model phases = initial seeds) (seeded : Bool) :
    model (phases ++ [if seeded then .Pending else .Unseen]) =
      initial (if seeded then insert phases.length seeds else seeds) := by
  have hknown : (model phases).known = seeds := congrArg RwLog.Optimized.ParallelClosure.State.known h
  have he : factsIn phases .Expanded = ∅ := congrArg RwLog.Optimized.ParallelClosure.State.expanded h
  have hf : factsIn phases .InFlight = ∅ := congrArg RwLog.Optimized.ParallelClosure.State.inFlight h
  have hp : factsIn phases .Pending = seeds := by
    simpa [model, he] using hknown
  cases seeded <;> simp [model, initial, factsIn_append, he, hf, hp]

@[simp] theorem initial_pending (seed : Finset Nat) : (initial seed).pending = seed := by
  simp [initial, RwLog.Optimized.ParallelClosure.State.pending]

private abbrev emptyQueue : Worker := ⟨Vec.new Usize, 0#usize⟩

private theorem empty_workers_spec (workers : Usize) :
    parallel_closure.empty_workers workers ⦃ out =>
      out.val = List.replicate workers.val emptyQueue ⦄ := by
  unfold parallel_closure.empty_workers parallel_closure.empty_workers_loop
  apply loop.spec_decr_nat (fun out : Vec Worker => workers.val - out.val.length)
    (fun out => out.val.length ≤ workers.val ∧ out.val = List.replicate out.val.length emptyQueue)
  · intro out ⟨hl, he⟩
    unfold parallel_closure.empty_workers_loop.body
    dsimp only
    split
    · rename_i hr
      have hlen : out.val.length < workers.val := by
        change out.len.val < workers.val at hr
        rwa [Vec.len_val] at hr
      have hu := workers.hrBounds
      rw [UScalar.rMax_eq_max, UScalar.max_USize_eq] at hu
      have hroom : out.val.length < Usize.max := by omega
      step with Vec.push_spec out emptyQueue hroom as ⟨next, hn⟩
      have hnl : next.val.length = out.val.length + 1 := by simp [hn]
      refine ⟨by omega, ?_, by omega⟩
      rw [hnl, List.replicate_succ', ← he, hn]
    · rename_i hge
      have hclosed : workers.val ≤ out.val.length := by
        change ¬ out.len.val < workers.val at hge
        simpa only [Vec.len_val, Nat.not_lt] using hge
      have hlen : out.val.length = workers.val := by omega
      rw [WP.spec_ok]
      rwa [hlen] at he
  · simp

structure InitAt (rules : List Rule) (seeded : List Bool) (workersCount : Nat)
    (workers : Vec Worker) (phases : Vec Phase) (pending fact : Usize) : Prop where
  workerLength : workers.val.length = workersCount
  bound : fact.val ≤ rules.length
  phasesLength : phases.val.length = fact.val
  modelEq : model phases.val = initial (seedFacts seeded fact.val)
  queues : QueuesAt (owner rules) (seedFacts seeded fact.val) (seedFacts seeded fact.val) workers
  count : pending.val = (seedFacts seeded fact.val).card

private theorem init_unseeded {rules : List Rule} {seeded : List Bool} {workersCount : Nat}
    {workers : Vec Worker} {phases : Vec Phase} {pending fact : Usize}
    (h : InitAt rules seeded workersCount workers phases pending fact)
    (hb : seeded[fact.val]? = some false) (hpos : fact.val < rules.length)
    (nextPhases : Vec Phase) (hp : nextPhases.val = phases.val ++ [.Unseen])
    (nextFact : Usize) (hn : nextFact.val = fact.val + 1) :
    InitAt rules seeded workersCount workers nextPhases pending nextFact := by
  have hs : seedFacts seeded nextFact.val = seedFacts seeded fact.val := by
    rw [hn, seedFacts_next, hb]
    simp
  refine ⟨h.workerLength, by omega, by simp [hp, h.phasesLength, hn], ?_, hs.symm ▸ h.queues, hs.symm ▸ h.count⟩
  rw [hp, hs]
  simpa using seeded_model_next phases.val _ h.modelEq false

private theorem init_seeded {rules : List Rule} {seeded : List Bool} {workersCount : Nat}
    {workers : Vec Worker} {phases : Vec Phase} {pending fact : Usize}
    (h : InitAt rules seeded workersCount workers phases pending fact)
    (hb : seeded[fact.val]? = some true) (hpos : fact.val < rules.length)
    (own : Usize) (hown : owner rules fact.val = own.val) (hwi : own.val < workers.val.length)
    (nextWorkers : Vec Worker) (queue : Vec Usize)
    (hq : queue.val = workers.val[own.val].facts.val ++ [fact])
    (hw : nextWorkers.val = workers.val.set own.val {workers.val[own.val] with facts := queue})
    (nextPhases : Vec Phase) (hp : nextPhases.val = phases.val ++ [.Pending])
    (pendingNext factNext : Usize) (hn : factNext.val = fact.val + 1)
    (hc : pendingNext.val = pending.val + 1) :
    InitAt rules seeded workersCount nextWorkers nextPhases pendingNext factNext := by
  have hs : seedFacts seeded factNext.val = insert fact.val (seedFacts seeded fact.val) := by
    rw [hn, seedFacts_next, hb]
    simp
  have hf : fact.val ∉ seedFacts seeded fact.val := by
    intro he
    exact (Nat.lt_irrefl fact.val) (Finset.mem_range.mp (seedFacts_subset seeded _ he))
  refine ⟨by simp [hw, h.workerLength], by omega, by simp [hp, h.phasesLength, hn], ?_, ?_, ?_⟩
  · rw [hp, hs]
    simpa [h.phasesLength] using seeded_model_next phases.val _ h.modelEq true
  · rw [hs]
    exact QueuesAt.push h.queues own fact hwi hf hown queue hq nextWorkers hw
  · rw [hs, Finset.card_insert_of_notMem hf, hc, h.count]

private theorem initialize_loop_spec (rules : Vec Rule) (seeded : Slice Bool)
    (workers : Vec Worker) (hseed : seeded.val.length = rules.val.length)
    (hrules : RulesAt rules.val workers.val.length)
    (hinit : workers.val = List.replicate workers.val.length emptyQueue) :
    parallel_closure.initialize_loop rules seeded workers (Vec.new Phase) 0#usize 0#usize ⦃
      outWorkers phases pending =>
      InitAt rules.val seeded.val workers.val.length outWorkers phases pending rules.len ⦄ := by
  unfold parallel_closure.initialize_loop
  apply loop.spec_decr_nat (fun (_, _, _, fact) => rules.val.length - fact.val)
    (fun (ls, phases, pending, fact) => InitAt rules.val seeded.val workers.val.length ls phases pending fact)
  · intro (ws, ps, pending, fact) h
    unfold parallel_closure.initialize_loop.body
    dsimp only
    split
    · rename_i hlt
      have hf : fact.val < rules.val.length := by
        change fact.val < rules.len.val at hlt
        rwa [Vec.len_val] at hlt
      have hs : fact.val < seeded.val.length := by rwa [hseed]
      step with Slice.index_usize_spec seeded fact hs as ⟨seed, he⟩
      have hmax := rules.len.hrBounds
      rw [UScalar.rMax_eq_max, UScalar.max_USize_eq, Vec.len_val] at hmax
      change rules.val.length ≤ Usize.max at hmax
      have hroom : fact.val + (1#usize).val ≤ Usize.max := by
        change fact.val + 1 ≤ Usize.max
        omega
      have hp : ps.val.length < Usize.max := by rw [h.phasesLength]; omega
      cases seed with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        step with Vec.push_spec ps .Unseen hp as ⟨ps', hps⟩
        step with Usize.add_spec (x := fact) (y := 1#usize) hroom as ⟨next, hn⟩
        refine ⟨init_unseeded h (by rw [List.getElem?_eq_getElem hs, ← he]) hf ps' hps next hn, ?_⟩
        change next.val = fact.val + 1 at hn
        omega
      | true =>
        simp only [ite_true]
        step with Vec.index_usize_spec rules fact hf as ⟨rule, hrule⟩
        have ho : rule.owner.val < ws.val.length := by
          rw [h.workerLength]
          exact (hrules _ (hrule ▸ List.getElem_mem hf)).1
        have hread : owner rules.val fact.val = rule.owner.val := by
          simp [owner, List.getElem?_eq_getElem hf, ← hrule]
        have hcount := Finset.card_le_card (seedFacts_subset seeded.val fact.val)
        rw [Finset.card_range] at hcount
        have hz := (h.queues _ ho).length_le
        have hspace : ws.val[rule.owner.val].facts.val.length < Usize.max := by omega
        step with enqueue_spec ws rule.owner fact ho hspace as ⟨ws', queue, hq, hw⟩
        step with Vec.push_spec ps .Pending hp as ⟨ps', hps⟩
        step with Usize.add_spec (x := pending) (y := 1#usize)
          (by change pending.val + 1 ≤ Usize.max; rw [h.count]; omega)
          as ⟨pending', hpending⟩
        step with Usize.add_spec (x := fact) (y := 1#usize) hroom as ⟨next, hn⟩
        refine ⟨init_seeded h (by rw [List.getElem?_eq_getElem hs, ← he]) hf
          rule.owner hread ho ws' queue hq hw ps' hps pending' next hn hpending, ?_⟩
        change next.val = fact.val + 1 at hn
        omega
    · rename_i hge
      have he : fact = rules.len := by
        apply UScalar.eq_of_val_eq
        change ¬ fact.val < rules.len.val at hge
        have hknown : rules.val.length ≤ fact.val := by simpa only [Vec.len_val, Nat.not_lt] using hge
        change fact.val = rules.val.length
        exact Nat.le_antisymm h.bound hknown
      exact (WP.spec_ok _).mpr (he ▸ h)
  · refine ⟨rfl, Nat.zero_le _, rfl, rfl, ?_, by simp⟩
    intro i hi
    have hw : workers.val[i] = emptyQueue := by
      have hget := congrArg (fun rows : List Worker => rows[i]?) hinit
      rw [List.getElem?_eq_getElem hi, List.getElem?_replicate_of_lt hi] at hget
      exact Option.some.inj hget
    rw [hw]
    exact ⟨by simp, by simp [ids], by simp [ids, owned], by simp [ids, owned]⟩

theorem initialize_spec (rules : Vec Rule) (seeded : Slice Bool) (workers : Usize)
    (hs : seeded.val.length = rules.val.length) (hr : RulesAt rules.val workers.val) :
    parallel_closure.initialize rules seeded workers ⦃ state =>
      Inv state ∧ state.rules = rules ∧ state.workers.val.length = workers.val ∧
        snapshot state = initial (seedFacts seeded.val seeded.val.length) ⦄ := by
  unfold parallel_closure.initialize
  step with empty_workers_spec workers as ⟨empty, hempty⟩
  have hl : empty.val.length = workers.val := by simp [hempty]
  step with initialize_loop_spec rules seeded empty hs (by rwa [hl]) (by rwa [hl])
    as ⟨ws, ps, pending, h⟩
  have he : rules.len.val = seeded.val.length := by simp [hs]
  refine ⟨?_, h.workerLength.trans hl, by simpa [snapshot, he] using h.modelEq⟩
  refine ⟨by rwa [h.workerLength, hl], by simpa using h.phasesLength, ?_, ?_, ?_⟩
  · change QueuesAt (owner rules.val) (model ps.val).known (model ps.val).pending ws
    rw [h.modelEq, initial_pending]
    exact h.queues
  · change pending.val = (model ps.val).pending.card
    rw [h.modelEq, initial_pending]
    exact h.count
  · change 0 = (model ps.val).inFlight.card
    simp [h.modelEq, initial]

private theorem bounded_spec (row : Slice Usize) (facts : Usize) :
    parallel_closure.bounded row facts ⦃ result =>
      result = true ↔ ∀ fact ∈ row.val, fact.val < facts.val ⦄ := by
  unfold parallel_closure.bounded parallel_closure.bounded_loop
  apply loop.spec_decr_nat (fun index : Usize => row.val.length - index.val)
    (fun index => index.val ≤ row.val.length ∧ ∀ f ∈ row.val.take index.val, f.val < facts.val)
  · intro i ⟨hi, hprev⟩
    unfold parallel_closure.bounded_loop.body
    dsimp only
    split
    · rename_i hlt
      have hp : i.val < row.val.length := by scalar_tac
      step with Slice.index_usize_spec row i hp as ⟨fact, hf⟩
      split
      · rename_i hbad
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        have hn := hall fact (hf ▸ List.getElem_mem hp)
        scalar_tac
      · rename_i hok
        have hnew : fact.val < facts.val := by scalar_tac
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        change next.val = i.val + 1 at hn
        refine ⟨by omega, ?_, by omega⟩
        rw [hn, List.take_succ_eq_append_getElem hp, ← hf]
        intro f hm
        rcases List.mem_append.mp hm with hl | hr
        · exact hprev f hl
        · obtain rfl := List.mem_singleton.mp hr
          exact hnew
    · rename_i hge
      have hl : i.val = row.val.length := by scalar_tac
      rw [hl, List.take_length] at hprev
      simpa [WP.spec_ok] using hprev
  · simp

private theorem valid_rules_spec (rules : Slice Rule) (workers : Usize) :
    parallel_closure.valid_rules rules workers ⦃ result => result = true ↔ RulesAt rules.val workers.val ⦄ := by
  unfold parallel_closure.valid_rules parallel_closure.valid_rules_loop
  apply loop.spec_decr_nat (fun index : Usize => rules.val.length - index.val)
    (fun index => index.val ≤ rules.val.length ∧ ∀ rule ∈ rules.val.take index.val,
      rule.owner.val < workers.val ∧ ∀ fact ∈ rule.consequences.val, fact.val < rules.val.length)
  · intro i ⟨hi, hprev⟩
    unfold parallel_closure.valid_rules_loop.body
    dsimp only
    split
    · rename_i hlt
      have hp : i.val < rules.val.length := by scalar_tac
      step with Slice.index_usize_spec rules i hp as ⟨rule, hread⟩
      have hm : rule ∈ rules.val := hread ▸ List.getElem_mem hp
      split
      · rename_i howner
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        intro hall
        have hb := (hall rule hm).1
        scalar_tac
      · rename_i howner
        have ho : rule.owner.val < workers.val := by scalar_tac
        step with bounded_spec rule.consequences.deref rules.len as ⟨checked, hc⟩
        split
        · rename_i ht
          have hrow : ∀ f ∈ rule.consequences.val, f.val < rules.val.length := by
            simpa [Vec.deref] using hc.mp ht
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          change next.val = i.val + 1 at hn
          refine ⟨by omega, ?_, by omega⟩
          rw [hn, List.take_succ_eq_append_getElem hp, ← hread]
          intro r hm
          rcases List.mem_append.mp hm with hl | hr
          · exact hprev r hl
          · obtain rfl := List.mem_singleton.mp hr
            exact ⟨ho, hrow⟩
        · rename_i hb
          rw [WP.spec_ok]
          simp only [Bool.false_eq_true, false_iff]
          intro hall
          apply hb
          apply hc.mpr
          simpa [Vec.deref] using (hall rule hm).2
    · rename_i hge
      have hl : i.val = rules.val.length := by scalar_tac
      rw [hl, List.take_length] at hprev
      simpa [WP.spec_ok, RulesAt] using hprev
  · simp

private theorem max_slots_spec :
    parallel_closure.MAX_SLOTS ⦃ limit => limit.val = RwLogVerified.ProducerStreams.maxSlots ⦄ := by
  simpa only [parallel_closure.MAX_SLOTS, parallel_closure.WORD_BYTES,
    producer_streams.MAX_SLOTS, producer_streams.WORD_BYTES]
    using RwLogVerified.ProducerStreams.max_slots_spec

def StartAt (rules : Vec Rule) (seeded : Slice Bool) (workers capacity : Usize) :
    parallel_closure.Start → Prop
  | .CapacityLimit =>
    RwLogVerified.ProducerStreams.maxSlots < capacity.val ∨
      capacity.val < rules.val.length ∨ capacity.val < workers.val
  | .InvalidSeeds => seeded.val.length ≠ rules.val.length
  | .InvalidRules => ¬ RulesAt rules.val workers.val
  | .Ready state =>
    Inv state ∧ state.rules = rules ∧ state.workers.val.length = workers.val ∧
      snapshot state = initial (seedFacts seeded.val seeded.val.length) ∧
      seeded.val.length = rules.val.length

theorem start_spec (rules : Vec Rule) (seeded : Slice Bool) (workers capacity : Usize) :
    parallel_closure.Coordinator.start rules seeded workers capacity ⦃ out =>
      StartAt rules seeded workers capacity out ⦄ := by
  unfold parallel_closure.Coordinator.start
  step with max_slots_spec as ⟨limit, hlimit⟩
  split
  · rename_i hcap
    rw [WP.spec_ok]
    exact Or.inl (by scalar_tac)
  · split
    · rename_i hcap
      rw [WP.spec_ok]
      exact Or.inr (.inl (by scalar_tac))
    · split
      · rename_i hcap
        rw [WP.spec_ok]
        exact Or.inr (.inr (by scalar_tac))
      · split
        · rename_i hs
          rw [WP.spec_ok]
          simp only [StartAt]
          scalar_tac
        · rename_i hs
          have hseed : seeded.val.length = rules.val.length := by scalar_tac
          step with valid_rules_spec rules.deref workers as ⟨valid, hv⟩
          split
          · rename_i hh
            have hvalid : RulesAt rules.val workers.val := by simpa [Vec.deref] using hv.mp hh
            step with initialize_spec rules seeded workers hseed hvalid as ⟨state, hi, hr, hw, hsem⟩
            exact ⟨hi, hr, hw, hsem, hseed⟩
          · rename_i hh
            rw [WP.spec_ok]
            intro hvalid
            exact hh (hv.mpr (by simpa [Vec.deref] using hvalid))

theorem Interleaving.start_exact {rules : Vec Rule} {seeded : Slice Bool}
    {workers capacity : Usize} {initialState final : Coordinator}
    {requests : List parallel_closure.Action} {events : List parallel_closure.Event}
    (hstart : parallel_closure.Coordinator.start rules seeded workers capacity =
      ok (.Ready initialState))
    (trace : Interleaving initialState requests events final)
    (hcomplete : final.is_complete = ok true) (fact : Usize) :
    final.published fact ⦃ result =>
      result = true ↔ RwLog.Optimized.SemiNaive.Reach (outgoing rules.val)
        (seedFacts seeded.val seeded.val.length) fact.val ⦄ := by
  have hs := start_spec rules seeded workers capacity
  rw [hstart, WP.spec_ok] at hs
  have hp : StartAt rules seeded workers capacity (.Ready initialState) := hs
  obtain ⟨hi, hr, _, hmodel, _⟩ := hp
  have hinv : RwLog.Optimized.ParallelClosure.Invariant (outgoing initialState.rules.val)
      (seedFacts seeded.val seeded.val.length) (snapshot initialState) := by
    rw [hmodel]
    exact RwLog.Optimized.ParallelClosure.initial_invariant _ _
  have he := trace.publication_exact hi hinv hcomplete fact
  rwa [hr] at he

end Initialization

/-- Two completed executions of the same initialized coordinator agree on
the fully published relation, independent of the order of deliveries. -/
theorem Interleaving.completed_known_eq
    {state first second : Coordinator} {actions₁ actions₂ : List parallel_closure.Action}
    {events₁ events₂ : List parallel_closure.Event} {seed : Finset Nat}
    (h : Inv state)
    (hinv : RwLog.Optimized.ParallelClosure.Invariant (outgoing state.rules.val) seed (snapshot state))
    (a : Interleaving state actions₁ events₁ first) (b : Interleaving state actions₂ events₂ second)
    (ha : first.is_complete = ok true) (hb : second.is_complete = ok true) :
    (snapshot first).known = (snapshot second).known := by
  obtain ⟨hfirst, _, _, hrun₁⟩ := a.refines h
  obtain ⟨hsecond, _, _, hrun₂⟩ := b.refines h
  have ha' := completion_spec first hfirst
  have hb' := completion_spec second hsecond
  rw [ha, WP.spec_ok] at ha'
  rw [hb, WP.spec_ok] at hb'
  have hi₁ := (RwLog.Optimized.ParallelClosure.run_preserves hinv hrun₁).1
  have hi₂ := (RwLog.Optimized.ParallelClosure.run_preserves hinv hrun₂).1
  ext fact
  exact (RwLog.Optimized.ParallelClosure.complete_exact hi₁ ha'.symm).trans
    (RwLog.Optimized.ParallelClosure.complete_exact hi₂ hb'.symm).symm

end RwLogVerified.ParallelClosure
