import RwLog.Optimized.DemandSccSource
import RwLogVerified.FiniteClosure
import RwLogVerified.Eval

/-!
# Native reachable demand groups

The table's keys are the immutable definition slots. The queue contains
precisely the demands discovered in checked bodies. A separate cursor marks
which slots have had both siblings of each supported union inspected.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.DemandSccSource

def Calls : eval.Expr → Usize → Prop
  | .Call target, key => key = target
  | .Or left right, key => Calls left key ∨ Calls right key
  | _, _ => False

def Seedless : eval.Expr → Prop
  | .Zero | .Call _ => True
  | .Or left right => Seedless left ∧ Seedless right
  | _ => False

/-- One unit for the node itself and one recursively for each visited child
of a supported union. Each non-union node is a single scan event. -/
def bodyCost : eval.Expr → Nat
  | .Or left right => 1 + bodyCost left + bodyCost right
  | _ => 1

/-- Exact fuel and refusal semantics of a left-to-right body scan. -/
def scanModel (size fuel : Nat) (expr : eval.Expr) (inspected : Nat) : Option demand_scc.Refusal × Nat :=
  if inspected = fuel then (some .WorkLimit, inspected)
  else
    match expr with
    | .Zero => (none, inspected + 1)
    | .Call key => (if key.val < size then none else some .InvalidName, inspected + 1)
    | .Or left right =>
      let (reason, spent) := scanModel size fuel left (inspected + 1)
      match reason with
      | none => scanModel size fuel right spent
      | some _ => (reason, spent)
    | .Span _ | .Seq _ _ | .And _ _ | .Conv _ => (some .Unsupported, inspected + 1)

def Edge (definitions : List eval.Expr) (source target : Usize) : Prop :=
  ∃ body, definitions[source.val]? = some body ∧ Calls body target

def Reaches (definitions : List eval.Expr) (start key : Usize) : Prop :=
  Relation.ReflTransGen (Edge definitions) start key

def rowsCost (definitions : List eval.Expr) (checked : List Usize) : Nat :=
  (checked.map fun key => (definitions[key.val]?.map bodyCost).getD 0).sum

private theorem rowsCost_snoc {definitions : List eval.Expr}
    {keys : List Usize} {key : Usize} {body : eval.Expr}
    (found : definitions[key.val]? = some body) :
    rowsCost definitions (keys ++ [key]) = rowsCost definitions keys + bodyCost body := by
  simp [rowsCost, found]

private theorem list_prefix_take {α : Type} {initial out : List α} (h : initial <+: out)
    (n : Nat) (hn : n ≤ initial.length) : out.take n = initial.take n := by
  obtain ⟨suffix, he⟩ := h
  rw [← he, List.take_append_of_le_length hn]

private structure IndexAt (size : Nat) (seen : List Bool) (keys : List Usize) : Prop where
  length : seen.length = size
  unique : keys.Nodup
  bounded : ∀ key ∈ keys, key.val < size
  count : keys.length = seen.countP id
  lookup : ∀ key : Usize, key.val < size → (seen[key.val]? = some true ↔ key ∈ keys)

private theorem IndexAt.length_le {size : Nat} {seen : List Bool} {keys : List Usize}
    (h : IndexAt size seen keys) : keys.length ≤ size := by
  rw [h.count, ← h.length]
  exact List.countP_le_length

private theorem initial_index {size : Nat} {seen : List Bool}
    (hseen : seen = List.replicate size false) : IndexAt size seen [] := by
  refine ⟨by simp [hseen], by simp, by simp, by simp [hseen], ?_⟩
  intro key hkey
  simp [hseen, hkey]

private structure Adds (initial : List Usize) (visited : Usize → Prop) (out : List Usize) : Prop where
  order : initial <+: out
  exact_keys : ∀ key, key ∈ out ↔ key ∈ initial ∨ visited key

private theorem Adds.none (keys : List Usize) : Adds keys (fun _ => False) keys :=
  ⟨⟨[], List.append_nil _⟩, by simp⟩

private theorem Adds.merge {initial mid out : List Usize} {p q : Usize → Prop}
    (left : Adds initial p mid) (right : Adds mid q out) :
    Adds initial (fun key => p key ∨ q key) out :=
  ⟨left.order.trans right.order, fun key => by rw [right.exact_keys, left.exact_keys, or_assoc]⟩

private theorem possible_false {nm : Option Nat → Sym} {names : Nat → Name} {arena : store.Store}
    {expr : eval.Expr} {body : Rel} (h : ExprAt nm names arena expr body) (flags : Name → Bool)
    (hs : Seedless expr) (deps : ∀ key, Calls expr key → flags (names key.val) = false) :
    Optimized.Productivity.possible flags body = false := by
  induction h with
  | zero => rfl
  | call key => exact deps key rfl
  | or hl hr il ir =>
    have hl' := il hs.1 (fun key he => deps key (Or.inl he))
    have hr' := ir hs.2 (fun key he => deps key (Or.inr he))
    simp [Optimized.Productivity.possible, hl', hr']
  | span _ | seq _ _ _ _ | and _ _ _ _ | conv _ _ => contradiction

private theorem enqueue_spec (size : Nat) (walk : demand_scc.Walk) (key : Usize)
    (h : IndexAt size walk.seen.val walk.keys.val) (hkey : key.val < size) :
    demand_scc.enqueue walk key ⦃ next =>
      IndexAt size next.seen.val next.keys.val ∧ next.inspected = walk.inspected ∧
        Adds walk.keys.val (· = key) next.keys.val ⦄ := by
  rw [demand_scc.enqueue]
  have hi : key.val < walk.seen.val.length := by rwa [h.length]
  step with Vec.index_usize_spec walk.seen key hi as ⟨entry, hentry⟩
  have hbit : walk.seen.val[key.val]? = some entry := by
    rw [List.getElem?_eq_getElem hi, ← hentry]
  cases entry with
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
    have hmem := (h.lookup key hkey).mp hbit
    exact ⟨h, rfl, ⟨⟨[], List.append_nil _⟩, fun k =>
      ⟨Or.inl, fun hm => hm.elim id (fun he => he ▸ hmem)⟩⟩⟩
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
    have hfresh : key ∉ walk.keys.val := by
      intro hm
      have ht := (h.lookup key hkey).mpr hm
      rw [hbit] at ht
      contradiction
    step with Vec.index_mut_usize_spec walk.seen key hi as ⟨old, put, _, hput⟩
    have hset : (put true).val = walk.seen.val.set key.val true := by rw [hput, Vec.set_val_eq]
    have hcount : (put true).val.countP id = walk.seen.val.countP id + 1 := by
      rw [hset, List.countP_set hi, ← hentry]
      simp
    have hlen : (put true).val.length = size := by rw [hset, List.length_set, h.length]
    have hbound : (put true).val.countP id ≤ (put true).val.length := List.countP_le_length
    have hroom : walk.keys.val.length < Usize.max := by
      have he := h.count
      scalar_tac
    step with Vec.push_spec walk.keys key hroom as ⟨keys, hkeys⟩
    refine ⟨⟨hlen, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [hkeys, ← List.concat_eq_append, List.nodup_concat] using And.intro hfresh h.unique
    · intro k hk
      rw [hkeys, List.mem_append, List.mem_singleton] at hk
      exact hk.elim (h.bounded k) (fun he => he ▸ hkey)
    · simp only [hkeys, List.length_append, List.length_singleton, hcount, h.count]
    · intro k hk
      by_cases he : k = key
      · subst k
        simp [hset, List.getElem?_set_self hi, hkeys]
      · have hv : k.val ≠ key.val := by
          intro hval
          apply he
          scalar_tac
        simpa only [hset, List.getElem?_set_ne hv.symm, hkeys, List.mem_append,
          List.mem_singleton, he, or_false] using h.lookup k hk
    · exact ⟨⟨[key], hkeys.symm⟩, fun k => by rw [hkeys, List.mem_append, List.mem_singleton]⟩

private structure ScanAt (size fuel : Nat) (expr : eval.Expr)
    (before : demand_scc.Walk) (out : Option demand_scc.Refusal × demand_scc.Walk) : Prop where
  index : IndexAt size out.2.seen.val out.2.keys.val
  fuelBound : out.2.inspected.val ≤ fuel
  model : scanModel size fuel expr before.inspected.val = (out.1, out.2.inspected.val)
  complete : out.1 = none → Seedless expr ∧ Adds before.keys.val (Calls expr) out.2.keys.val ∧
    out.2.inspected.val = before.inspected.val + bodyCost expr

private theorem scan_spec (size : Nat) (fuel : Usize) (expr : eval.Expr) (walk : demand_scc.Walk)
    (h : IndexAt size walk.seen.val walk.keys.val) (hf : walk.inspected.val ≤ fuel.val) :
    demand_scc.scan expr fuel walk ⦃ ScanAt size fuel.val expr walk ⦄ := by
  rw [demand_scc.scan]
  by_cases he : walk.inspected = fuel
  · rw [ite_eq_left he, WP.spec_ok]
    refine ⟨h, hf, ?_, by simp⟩
    cases expr <;> simp [scanModel, he]
  · rw [ite_eq_right he]
    have hv : walk.inspected.val ≠ fuel.val := by
      intro heq
      apply he
      scalar_tac
    have hlt : walk.inspected.val < fuel.val := by omega
    step with Usize.add_spec (x := walk.inspected) (y := 1#usize) (by scalar_tac) as ⟨inc, hinc⟩
    have hi : inc.val = walk.inspected.val + 1 := by scalar_tac
    have hf' : inc.val ≤ fuel.val := by omega
    cases expr <;> try dsimp only
    case Zero =>
      rw [WP.spec_ok]
      exact ⟨h, hf', by simp [scanModel, hv, hi], fun _ => ⟨trivial, Adds.none _, hi⟩⟩
    case Span | Seq | And | Conv =>
      rw [WP.spec_ok]
      exact ⟨h, hf', by simp [scanModel, hv, hi], by simp⟩
    case Call key =>
      change WP.spec (if key ≥ walk.seen.len then
        ok (some demand_scc.Refusal.InvalidName, { walk with inspected := inc })
        else do
          let next ← demand_scc.enqueue { walk with inspected := inc } key
          ok (none, next)) _
      split
      · rename_i hbad
        have hbad' : ¬ key.val < size := by
          have hlen := h.length
          scalar_tac
        rw [WP.spec_ok]
        exact ⟨h, hf', by simp [scanModel, hv, hi, hbad'], by simp⟩
      · rename_i hgood
        have hk : key.val < size := by
          have hlen := h.length
          scalar_tac
        step with enqueue_spec size { walk with inspected := inc } key h hk as ⟨after, ha, hclock, hkeys⟩
        have hi' : after.inspected.val = walk.inspected.val + 1 := by
          change after.inspected = inc at hclock
          rw [hclock, hi]
        have hbound : after.inspected.val ≤ fuel.val := by omega
        exact ⟨ha, hbound, by simp [scanModel, hv, hk, hi'], fun _ => ⟨trivial, hkeys, hi'⟩⟩
    case Or left right =>
      step with scan_spec size fuel left { walk with inspected := inc } h hf' as ⟨reason, next, hl⟩
      cases reason with
      | some refusal =>
        rw [WP.spec_ok]
        have hm := hl.model
        change scanModel size fuel left inc.val = (some refusal, next.inspected.val) at hm
        rw [hi] at hm
        exact ⟨hl.index, hl.fuelBound, by simp [scanModel, hv, hm], by simp⟩
      | none =>
        have hm := hl.model
        change scanModel size fuel left inc.val = (none, next.inspected.val) at hm
        rw [hi] at hm
        refine WP.spec_mono (scan_spec size fuel right next hl.index hl.fuelBound) ?_
        rintro ⟨reason, after⟩ hr
        refine ⟨hr.index, hr.fuelBound, ?_, ?_⟩
        · simpa [scanModel, hv, hm] using hr.model
        · intro hnone
          obtain ⟨hls, hld, hlc⟩ := hl.complete rfl
          obtain ⟨hrs, hrd, hrc⟩ := hr.complete hnone
          refine ⟨⟨hls, hrs⟩, hld.merge hrd, ?_⟩
          change next.inspected.val = inc.val + bodyCost left at hlc
          change after.inspected.val = next.inspected.val + bodyCost right at hrc
          simp only [bodyCost]
          omega
termination_by sizeOf expr

private def RowChecked (defs : List eval.Expr) (keys : List Usize) (key : Usize) : Prop :=
  ∃ body, defs[key.val]? = some body ∧ Seedless body ∧
    ∀ dependency, Calls body dependency → dependency ∈ keys

structure Certificate (defs : List eval.Expr) (start : Usize) (keys : List Usize) : Prop where
  distinct : keys.Nodup
  inRange : ∀ key ∈ keys, key.val < defs.length
  reachable : ∀ key, key ∈ keys ↔ Reaches defs start key
  checked : ∀ key ∈ keys, RowChecked defs keys key

/-- Every refusal from a body scan is justified by an actual reachable row
and an exact bounded scan of that row after the completed prefix. -/
def TraversalAt (defs : List eval.Expr) (start : Usize) (fuel : Nat) (out : demand_scc.Observation) : Prop :=
  out.inspected.val ≤ fuel ∧
    match out.outcome with
    | .Empty keys => Certificate defs start keys.val ∧ out.inspected.val = rowsCost defs keys.val
    | .Refused refusal =>
      ∃ priorKeys : List Usize, ∃ current : Usize, ∃ body : eval.Expr,
        priorKeys.length + 1 ≤ defs.length ∧ (∀ key ∈ priorKeys, Reaches defs start key) ∧
        Reaches defs start current ∧ defs[current.val]? = some body ∧
        scanModel defs.length fuel body (rowsCost defs priorKeys) = (some refusal, out.inspected.val)
    | .CapacityLimit => False

private structure WalkAt (defs : List eval.Expr) (start : Usize) (fuel : Nat)
    (state : demand_scc.Walk × Usize) : Prop where
  index : IndexAt defs.length state.1.seen.val state.1.keys.val
  cursor : state.2.val ≤ state.1.keys.val.length
  root : start ∈ state.1.keys.val
  reached : ∀ key ∈ state.1.keys.val, Reaches defs start key
  checked : ∀ key ∈ state.1.keys.val.take state.2.val, RowChecked defs state.1.keys.val key
  work : state.1.inspected.val = rowsCost defs (state.1.keys.val.take state.2.val)
  fuelBound : state.1.inspected.val ≤ fuel

private theorem traverse_loop_spec (defs : Slice eval.Expr) (start fuel : Usize)
    (walk : demand_scc.Walk) (cursor : Usize) (h : WalkAt defs.val start fuel.val (walk, cursor)) :
    demand_scc.traverse_loop defs fuel walk cursor ⦃ TraversalAt defs.val start fuel.val ⦄ := by
  unfold demand_scc.traverse_loop
  apply loop.spec_decr_nat
    (fun state : demand_scc.Walk × Usize => defs.val.length - state.2.val)
    (WalkAt defs.val start fuel.val)
  · rintro ⟨walk, cursor⟩ ⟨hindex, hcursor, hroot, hreach, hchecked, hwork, hfuel⟩
    unfold demand_scc.traverse_loop.body
    dsimp only at hindex hcursor hroot hreach hchecked hwork hfuel ⊢
    split
    · rename_i hlt
      have hpos : cursor.val < walk.keys.val.length := by scalar_tac
      step with Vec.index_usize_spec walk.keys cursor hpos as ⟨key, hkey⟩
      have hm : key ∈ walk.keys.val := by simpa only [← hkey] using List.getElem_mem hpos
      have hb : key.val < defs.val.length := hindex.bounded key hm
      step with Slice.index_usize_spec defs key hb as ⟨body, hbody⟩
      have hfound : defs.val[key.val]? = some body := by
        rw [List.getElem?_eq_getElem hb, ← hbody]
      step with scan_spec defs.val.length fuel body walk hindex hfuel as ⟨reason, next, hnext⟩
      cases reason with
      | some refusal =>
        simp only [demand_scc.refuse, bind_ok, WP.spec_ok]
        refine ⟨hnext.fuelBound, walk.keys.val.take cursor.val, key, body, ?_, ?_,
          hreach key hm, hfound, ?_⟩
        · have hlen := hindex.length_le
          simp only [List.length_take]
          omega
        · exact fun prior hp => hreach prior (List.mem_of_mem_take hp)
        · rw [← hwork]
          exact hnext.model
      | none =>
        obtain ⟨hseed, hadded, hclock⟩ := hnext.complete rfl
        dsimp only at hadded hclock
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨cursor', hcursor'⟩
        have hc : cursor'.val = cursor.val + 1 := by scalar_tac
        have hgrows := hadded.order.length_le
        have hdense := hindex.length_le
        have hprefix : next.keys.val.take cursor'.val = walk.keys.val.take cursor.val ++ [key] := by
          rw [list_prefix_take hadded.order _ (by omega), hc, List.take_succ_eq_append_getElem hpos, ← hkey]
        refine ⟨⟨hnext.index, by change cursor'.val ≤ next.keys.val.length; omega,
          (hadded.exact_keys start).mpr (Or.inl hroot), ?_, ?_, ?_, hnext.fuelBound⟩, by omega⟩
        · intro later hLater
          rcases (hadded.exact_keys later).mp hLater with hOld | hNew
          · exact hreach later hOld
          · exact (hreach key hm).tail ⟨body, hfound, hNew⟩
        · intro earlier he
          change earlier ∈ next.keys.val.take cursor'.val at he
          rw [hprefix, List.mem_append, List.mem_singleton] at he
          rcases he with already | rfl
          · obtain ⟨previous, hprevious, hs, hdeps⟩ := hchecked earlier already
            exact ⟨previous, hprevious, hs, fun dep hd => (hadded.exact_keys dep).mpr (Or.inl (hdeps dep hd))⟩
          · exact ⟨body, hfound, hseed, fun dep hd => (hadded.exact_keys dep).mpr (Or.inr hd)⟩
        · change next.inspected.val = rowsCost defs.val (next.keys.val.take cursor'.val)
          rw [hprefix, rowsCost_snoc hfound, ← hwork]
          exact hclock
    · rename_i hge
      have hc : cursor.val = walk.keys.val.length := by scalar_tac
      have hclosed : ∀ key ∈ walk.keys.val, RowChecked defs.val walk.keys.val key := by
        simpa [hc] using hchecked
      have hcovered (key : Usize) (path : Reaches defs.val start key) : key ∈ walk.keys.val := by
        induction path with
        | refl => exact hroot
        | @tail earlier last _ edge ih =>
          obtain ⟨body, hbody, _, deps⟩ := hclosed earlier ih
          obtain ⟨otherBody, hfrom, call⟩ := edge
          rw [hbody, Option.some.injEq] at hfrom
          subst otherBody
          exact deps last call
      rw [WP.spec_ok]
      exact ⟨hfuel, ⟨hindex.unique, hindex.bounded, fun key => ⟨hreach key, hcovered key⟩, hclosed⟩,
        by simpa only [hc, List.take_length] using hwork⟩
  · exact h

/-- Top-level capacity and invalid root keys are handled before any body
work. A valid request gives the exact bounded traversal observation. -/
def DecisionAt (defs : List eval.Expr) (query : eval.Expr) (capacity fuel : Nat)
    (out : demand_scc.Observation) : Prop :=
  match query with
  | .Call start =>
    if defs.length > capacity then out = ⟨.CapacityLimit, 0#usize⟩
    else if start.val ≥ defs.length then out = ⟨.Refused .InvalidName, 0#usize⟩
    else TraversalAt defs start fuel out
  | _ => out = ⟨.Refused .Unsupported, 0#usize⟩

theorem try_close_spec (defs : Slice eval.Expr) (query : eval.Expr) (capacity fuel : Usize) :
    demand_scc.try_close defs query capacity fuel ⦃ DecisionAt defs.val query capacity.val fuel.val ⦄ := by
  unfold demand_scc.try_close
  cases query with
  | Zero | Span _ | Or _ _ | Seq _ _ | And _ _ | Conv _ =>
    exact (WP.spec_ok _).mpr rfl
  | Call start =>
    change WP.spec (if defs.len > capacity then
      ok ⟨demand_scc.Outcome.CapacityLimit, 0#usize⟩
      else if start ≥ defs.len then demand_scc.refuse .InvalidName 0#usize
      else do
        let seen ← finite_closure.empty_membership defs.len
        let walk ← demand_scc.enqueue ⟨seen, Vec.new Usize, 0#usize⟩ start
        demand_scc.traverse defs fuel walk) _
    by_cases hcap : defs.val.length > capacity.val
    · have hcap' : defs.len > capacity := by scalar_tac
      rw [ite_eq_left hcap', WP.spec_ok]
      simp [DecisionAt, hcap]
    · have hcap' : ¬ defs.len > capacity := by scalar_tac
      rw [ite_eq_right hcap']
      by_cases hbad : start.val ≥ defs.val.length
      · have hbad' : start ≥ defs.len := by scalar_tac
        rw [ite_eq_left hbad', demand_scc.refuse, WP.spec_ok]
        simp [DecisionAt, hcap, hbad]
      · have hroot : start.val < defs.val.length := by omega
        have hroot' : ¬ start ≥ defs.len := by scalar_tac
        rw [ite_eq_right hroot']
        refine WP.spec_mono ?_ (fun out (h : TraversalAt defs.val start fuel.val out) => ?_)
        · step with FiniteClosure.empty_membership_spec defs.len as ⟨seen, hseen⟩
          let initial : demand_scc.Walk := ⟨seen, Vec.new Usize, 0#usize⟩
          have hi : IndexAt defs.val.length initial.seen.val initial.keys.val := by
            apply initial_index
            have hslen : defs.len.val = defs.val.length := by scalar_tac
            simpa only [initial, hslen] using hseen
          step with enqueue_spec defs.val.length initial start hi hroot as ⟨walk, hw, ht, ha⟩
          have hm : ∀ key, key ∈ walk.keys.val ↔ key = start := by
            intro key
            simpa [initial, Vec.new] using ha.exact_keys key
          have ht0 : walk.inspected.val = 0 := by
            change walk.inspected = 0#usize at ht
            rw [ht]
            rfl
          apply traverse_loop_spec defs start fuel walk 0#usize
          refine ⟨hw, by simp, (hm _).mpr rfl, ?_, ?_, ?_, ?_⟩
          · intro key hk
            have he := (hm key).mp hk
            subst key
            exact .refl
          · simp
          · simpa [rowsCost] using ht0
          · simp [ht0]
        · simpa [DecisionAt, hcap, hbad] using h

private theorem scanModel_complete (size fuel : Nat) (expr : eval.Expr) (inspected : Nat)
    (hseed : Seedless expr) (hkeys : ∀ key, Calls expr key → key.val < size)
    (hroom : inspected + bodyCost expr ≤ fuel) :
    scanModel size fuel expr inspected = (none, inspected + bodyCost expr) := by
  induction expr generalizing inspected with
  | Zero =>
    have hroom' : inspected + 1 ≤ fuel := hroom
    have hne : inspected ≠ fuel := by omega
    simp [scanModel, hne, bodyCost]
  | Call key =>
    have hroom' : inspected + 1 ≤ fuel := hroom
    have hne : inspected ≠ fuel := by omega
    have hk := hkeys key rfl
    simp [scanModel, hne, hk, bodyCost]
  | Span _ | Seq _ _ _ _ | And _ _ _ _ | Conv _ _ => contradiction
  | Or left right hl hr =>
    have hroom' : inspected + 1 + bodyCost left + bodyCost right ≤ fuel := by
      simpa [bodyCost, Nat.add_assoc] using hroom
    have hne : inspected ≠ fuel := by omega
    have hleft := hl (inspected + 1) hseed.1 (fun key hk => hkeys key (Or.inl hk)) (by omega)
    have hright := hr (inspected + 1 + bodyCost left) hseed.2
      (fun key hk => hkeys key (Or.inr hk)) hroom'
    simp only [scanModel, hne, ite_false, hleft]
    rw [hright]
    simp [bodyCost, Nat.add_assoc]

private theorem rows_cost_bound {defs : List eval.Expr} {start : Usize} (keys : List Usize)
    (perRow : Nat) (hkeys : ∀ key ∈ keys, Reaches defs start key)
    (hrows : ∀ key, Reaches defs start key → ∃ body, defs[key.val]? = some body ∧ bodyCost body ≤ perRow) :
    rowsCost defs keys ≤ keys.length * perRow := by
  induction keys with
  | nil => simp [rowsCost]
  | cons key tail ih =>
    obtain ⟨body, hbody, hcost⟩ := hrows key (hkeys key (by simp))
    have htail := ih (fun k hk => hkeys k (List.mem_cons_of_mem key hk))
    change ((defs[key.val]?.map bodyCost).getD 0 + rowsCost defs tail) ≤ (tail.length + 1) * perRow
    rw [hbody, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact Nat.add_le_add htail hcost

/-- A finite reachable component and its zero exits complete within the
dense slot limit and a body-work allowance per definition. -/
theorem try_close_complete_spec (defs : Slice eval.Expr) (start capacity fuel : Usize)
    (perRow : Nat) (hroot : start.val < defs.val.length) (hcap : defs.val.length ≤ capacity.val)
    (hbudget : defs.val.length * perRow ≤ fuel.val)
    (hrows : ∀ key, Reaches defs.val start key → ∃ body, defs.val[key.val]? = some body ∧
      Seedless body ∧ (∀ dep, Calls body dep → dep.val < defs.val.length) ∧ bodyCost body ≤ perRow) :
    demand_scc.try_close defs (.Call start) capacity fuel ⦃ out =>
      ∃ keys, out.outcome = .Empty keys ∧ Certificate defs.val start keys.val ∧
        out.inspected.val = rowsCost defs.val keys.val ∧ out.inspected.val ≤ fuel.val ⦄ := by
  refine WP.spec_mono (try_close_spec defs (.Call start) capacity fuel) ?_
  intro out hresult
  have htraversal : TraversalAt defs.val start fuel.val out := by
    simpa [DecisionAt, Nat.not_lt_of_ge hcap, Nat.not_le.mpr hroot] using hresult
  obtain ⟨hfuel, hresult⟩ := htraversal
  cases hout : out.outcome with
  | Empty keys =>
    rw [hout] at hresult
    exact ⟨keys, rfl, hresult.1, hresult.2, hfuel⟩
  | CapacityLimit =>
    rw [hout] at hresult
    contradiction
  | Refused reason =>
    rw [hout] at hresult
    obtain ⟨priorKeys, key, body, hlen, hprefix, hpath, hfound, hmodel⟩ := hresult
    obtain ⟨other, hother, hseed, hdeps, hbound⟩ := hrows key hpath
    rw [hfound, Option.some.injEq] at hother
    subst other
    have hspent : rowsCost defs.val priorKeys ≤ priorKeys.length * perRow :=
      rows_cost_bound priorKeys perRow hprefix (fun k hk => by
        obtain ⟨e, he, _, _, hb⟩ := hrows k hk
        exact ⟨e, he, hb⟩)
    have hr : rowsCost defs.val priorKeys + bodyCost body ≤ fuel.val := calc
      _ ≤ priorKeys.length * perRow + perRow := Nat.add_le_add hspent hbound
      _ = (priorKeys.length + 1) * perRow := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ defs.val.length * perRow := Nat.mul_le_mul_right _ hlen
      _ ≤ _ := hbudget
    rw [scanModel_complete defs.val.length fuel.val body _ hseed hdeps hr] at hmodel
    have impossible := congrArg Prod.fst hmodel
    cases impossible

open Optimized.DemandSccSource (closedNames_exact)

private theorem Certificate.source_empty {nm : Option Nat → Sym} {names : Nat → Name}
    {arena : store.Store} {P : Program} {defs : Slice eval.Expr} {start : Usize} {keys : List Usize}
    (cert : Certificate defs.val start keys) (hP : ProgramAt nm names arena defs P)
    {key : Usize} (hkey : key ∈ keys) : P.pairs (.call (names key.val)) = ∅ := by
  classical
  let namesInGroup : List Name := keys.map (fun k => names k.val)
  let flags : Name → Bool := fun goalName => decide (goalName ∉ namesInGroup)
  have hzero {goalName : Name} (hm : goalName ∈ namesInGroup) : flags goalName = false := by
    simp [flags, hm]
  apply closedNames_exact (P := P) (flags := flags)
  · intro goalName hflag
    have hmem : goalName ∈ namesInGroup := by simpa [flags] using hflag
    obtain ⟨key, hk, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨body, hbody, hseed, hdeps⟩ := cert.checked key hk
    have he := hP key.val
    rw [hbody] at he
    exact possible_false he flags hseed (fun dependency hd =>
      hzero (List.mem_map_of_mem (hdeps dependency hd)))
  · exact hzero (List.mem_map_of_mem hkey)

/-- A certificate for a reachable group closes every included name, and in
particular the requested call. -/
theorem try_close_source_spec {nm : Option Nat → Sym} {names : Nat → Name} {arena : store.Store}
    (defs : Slice eval.Expr) (query : eval.Expr) (capacity fuel : Usize) (P : Program) (q : Rel)
    (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena query q) :
    demand_scc.try_close defs query capacity fuel ⦃ out =>
      DecisionAt defs.val query capacity.val fuel.val out ∧
      match out.outcome with
      | .Empty _ => P.pairs q = ∅
      | .Refused _ | .CapacityLimit => True ⦄ := by
  refine WP.spec_mono (try_close_spec defs query capacity fuel) ?_
  intro out decision
  refine ⟨decision, ?_⟩
  cases h : out.outcome with
  | Refused _ | CapacityLimit => trivial
  | Empty keys =>
    cases hq with
    | zero | span _ | or _ _ | seq _ _ | and _ _ | conv _ =>
      have declined : out = ⟨.Refused .Unsupported, 0#usize⟩ := decision
      rw [declined] at h
      contradiction
    | call start =>
      by_cases hcap : defs.val.length > capacity.val
      · have declined : out = ⟨.CapacityLimit, 0#usize⟩ := by
          simpa only [DecisionAt, hcap, ite_true] using decision
        rw [declined] at h
        contradiction
      by_cases hkey : start.val ≥ defs.val.length
      · have declined : out = ⟨.Refused .InvalidName, 0#usize⟩ := by
          simpa only [DecisionAt, hcap, hkey, ite_false, ite_true] using decision
        rw [declined] at h
        contradiction
      have traversed : TraversalAt defs.val start fuel.val out := by
        simpa only [DecisionAt, hcap, hkey, ite_false] using decision
      obtain ⟨_, hcert⟩ := traversed
      rw [h] at hcert
      exact hcert.1.source_empty hP ((hcert.1.reachable start).mpr .refl)

end RwLogVerified.DemandSccSource
