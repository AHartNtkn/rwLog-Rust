import RwLog.Optimized.DemandAlias
import RwLogVerified.Eval
import RwlogCore.Funs

/-! An exact certificate for demanded, functional alias chains. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.DemandAlias

open Optimized.DemandAlias (Body classify Path)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private def decodeBody (names : Nat → Name) : demand_alias.Body → Body
  | .Zero => .zero
  | .Alias target => .alias (names target.val)
  | .Other => .outside

private theorem inspect_body_spec {arena : store.Store} {expr : eval.Expr} {body : Rel}
    (h : ExprAt nm names arena expr body) :
    demand_alias.inspect_body expr ⦃ out => decodeBody names out = classify body ⦄ := by
  cases h with
  | or left right => cases left <;> cases right <;> exact (WP.spec_ok _).mpr rfl
  | zero | span _ | seq _ _ | and _ _ | conv _ | call _ => exact (WP.spec_ok _).mpr rfl

private theorem init_spec (defs : Slice eval.Expr) :
    demand_alias.try_close_loop0 defs (Vec.new (Option Usize)) ⦃ table =>
      table.val.length = defs.val.length ∧ ∀ value ∈ table.val, value = none ⦄ := by
  unfold demand_alias.try_close_loop0
  refine loop.spec_decr_nat (fun table : Vec (Option Usize) => defs.val.length - table.val.length)
    (fun table => table.val.length ≤ defs.val.length ∧ ∀ value ∈ table.val, value = none)
    _ _ _ ?_ (by simp [Vec.new])
  intro table ⟨hlen, hall⟩
  unfold demand_alias.try_close_loop0.body
  dsimp only
  split
  · rename_i h
    have hlt : table.val.length < defs.val.length := by scalar_tac
    step with Vec.push_spec table (none : Option Usize) (by scalar_tac) as ⟨next, hnext⟩
    have he : next.val.length = table.val.length + 1 := by simp [hnext]
    refine ⟨by omega, ?_, by omega⟩
    intro value hv
    rw [hnext, List.mem_append, List.mem_singleton] at hv
    exact hv.elim (hall _) id
  · rename_i h
    have hzero : table.val.length = defs.val.length := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨hzero, hall⟩

/-- A dense entry either gives a position in the inspected path or certifies
    that this index is absent from the path. -/
private structure SeenAt (table : List (Option Usize)) (chain : List Usize) (size : Nat) : Prop where
  length : table.length = size
  seen : ∀ key : Usize, key.val < size →
    match table[key.val]? with
    | none => False
    | some none => key ∉ chain
    | some (some position) => chain[position.val]? = some key

private theorem SeenAt.initial (table : List (Option Usize)) (size : Nat)
    (hlen : table.length = size) (hall : ∀ value ∈ table, value = none) :
    SeenAt table [] size := by
  refine ⟨hlen, ?_⟩
  intro key hkey
  have hb : key.val < table.length := hlen.symm ▸ hkey
  rw [List.getElem?_eq_getElem hb, hall _ (List.getElem_mem hb)]
  simp

private theorem SeenAt.advance {table : List (Option Usize)} {chain : List Usize} {size : Nat}
    (h : SeenAt table chain size) (current position : Usize) (hkey : current.val < size)
    (hposition : position.val = chain.length) :
    SeenAt (table.set current.val (some position)) (chain ++ [current]) size := by
  refine ⟨by simp [h.length], ?_⟩
  intro key hk
  by_cases he : key = current
  · subst key
    rw [List.getElem?_set_self (by simpa [h.length] using hkey)]
    simp [hposition]
  · have hne : key.val ≠ current.val := by
      intro hv
      apply he
      scalar_tac
    rw [List.getElem?_set_ne hne.symm]
    have hp := h.seen key hk
    cases hg : table[key.val]? with
    | none => simp only [hg] at hp
    | some entry =>
      cases entry with
      | none =>
        simp only [hg] at hp
        simp [hp, he]
      | some earlier =>
        simp only [hg] at hp
        change (chain ++ [current])[earlier.val]? = some key
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]
        exact hp

private def encodeName (names : Nat → Name) (key : Usize) : Name := names key.val

structure Trace (P : Program) (names : Nat → Name) (size : Nat) (start : Usize)
    (visited : List Usize) (current : Usize) : Prop where
  path : Path P (encodeName names) start visited current
  distinct : visited.Nodup
  inRange : ∀ key ∈ visited, key.val < size

/-- The certificate retains each distinct inspected row and its exact closing
    edge. No uninspected name participates in the completion proof. -/
structure Certificate (P : Program) (names : Nat → Name) (size fuel : Nat) (start : Usize)
    (closed : demand_alias.Closed) : Prop where
  distinct : closed.chain.val.Nodup
  inRange : ∀ key ∈ closed.chain.val, key.val < size
  withinFuel : closed.chain.val.length ≤ fuel
  endpoint : match closed.cycle_start with
    | none => ∃ stem current, closed.chain.val = stem ++ [current] ∧
      Path P (encodeName names) start stem current ∧ classify (P.body (names current.val)) = .zero
    | some position => ∃ current, closed.chain.val[position.val]? = some current ∧
      Path P (encodeName names) start closed.chain.val current

theorem Certificate.empty {P : Program} {names : Nat → Name} {size fuel : Nat}
    {start : Usize} {closed : demand_alias.Closed}
    (h : Certificate P names size fuel start closed) :
    P.pairs (.call (names start.val)) = ∅ := by
  have hend := h.endpoint
  cases he : closed.cycle_start with
  | none =>
    rw [he] at hend
    obtain ⟨stem, current, hchain, hp, hz⟩ := hend
    exact hp.zero_empty hz
  | some position =>
    rw [he] at hend
    obtain ⟨current, hpos, hp⟩ := hend
    exact hp.cycle_empty (List.mem_of_getElem? hpos)

def CallResultAt (P : Program) (names : Nat → Name) (size fuel : Nat) (start : Usize)
    (out : demand_alias.Observation) : Prop :=
  match out.outcome with
  | .Empty closed => out.inspected.val = closed.chain.val.length ∧
      Certificate P names size fuel start closed ∧ P.pairs (.call (names start.val)) = ∅
  | .Unsupported => ∃ visited current, Trace P names size start visited current ∧
      current.val < size ∧ current ∉ visited ∧ classify (P.body (names current.val)) = .outside ∧
      out.inspected.val = visited.length + 1 ∧ out.inspected.val ≤ fuel
  | .InvalidName => ∃ visited current, Trace P names size start visited current ∧
      size ≤ current.val ∧ out.inspected.val = visited.length ∧ visited.length ≤ fuel
  | .WorkLimit => ∃ visited current, Trace P names size start visited current ∧
      current.val < size ∧ current ∉ visited ∧ out.inspected.val = visited.length ∧ visited.length = fuel
  | .CapacityLimit => False

private structure WalkState (P : Program) (names : Nat → Name) (size fuel : Nat) (start : Usize)
    (state : Usize × Vec (Option Usize) × Vec Usize) : Prop where
  index : SeenAt state.2.1.val state.2.2.val size
  trace : Trace P names size start state.2.2.val state.1
  inspected : state.2.2.val.length ≤ fuel

private theorem walk_spec (arena : store.Store) (defs : Slice eval.Expr) (P : Program)
    (hP : ProgramAt nm names arena defs P) (fuel start : Usize) (table : Vec (Option Usize))
    (hi : SeenAt table.val [] defs.val.length) :
    demand_alias.try_close_loop1 defs fuel start table (Vec.new Usize) ⦃ out =>
      CallResultAt P names defs.val.length fuel.val start out ⦄ := by
  unfold demand_alias.try_close_loop1
  refine loop.spec_decr_nat (fun st : Usize × Vec (Option Usize) × Vec Usize =>
    fuel.val - st.2.2.val.length) (WalkState P names defs.val.length fuel.val start) _ _ _ ?_ ?_
  · rintro ⟨current, seen, chain⟩ ⟨hIndex, hTrace, hfuel⟩
    unfold demand_alias.try_close_loop1.body
    dsimp only at hIndex hTrace hfuel ⊢
    split
    · rename_i hbad
      have hbad' : defs.val.length ≤ current.val := by scalar_tac
      have hcount : chain.len.val = chain.val.length := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨chain.val, current, hTrace, hbad', hcount, hfuel⟩
    · rename_i hlt
      have hkey : current.val < defs.val.length := by scalar_tac
      have hseen : current.val < seen.val.length := by rwa [hIndex.length]
      step with Vec.index_usize_spec seen current hseen as ⟨entry, he⟩
      have hEntry := hIndex.seen current hkey
      rw [List.getElem?_eq_getElem hseen, ← he] at hEntry
      cases entry with
      | some slot =>
        dsimp only
        simp only [demand_alias.empty, bind_ok, WP.spec_ok]
        have hpos : chain.val[slot.val]? = some current := hEntry
        have hcount : chain.len.val = chain.val.length := by scalar_tac
        exact ⟨hcount, ⟨hTrace.distinct, hTrace.inRange, hfuel, current, hpos, hTrace.path⟩,
          hTrace.path.cycle_empty (List.mem_of_getElem? hpos)⟩
      | none =>
        dsimp only
        have hfresh : current ∉ chain.val := hEntry
        split
        · rename_i hfull
          have ht : chain.val.length = fuel.val := by scalar_tac
          have hcount : chain.len.val = chain.val.length := by scalar_tac
          rw [WP.spec_ok]
          exact ⟨chain.val, current, hTrace, hkey, hfresh, hcount, ht⟩
        · rename_i hnotfull
          have hroom : chain.val.length < fuel.val := by scalar_tac
          have hpos : chain.len.val = chain.val.length := by scalar_tac
          step with Vec.index_mut_usize_spec seen current hseen as ⟨old, put, hOld, hPut⟩
          step with Vec.push_spec chain current (by scalar_tac) as ⟨added, hadded⟩
          have haddedLen : added.val.length = chain.val.length + 1 := by simp [hadded]
          have hwithin : added.val.length ≤ fuel.val := by omega
          have hdist : added.val.Nodup := by
            rw [hadded, List.nodup_append]
            refine ⟨hTrace.distinct, by simp, ?_⟩
            intro key hmem other ho
            have he : other = current := by simpa using ho
            subst other
            exact fun he => hfresh (he ▸ hmem)
          have hdense : ∀ key ∈ added.val, key.val < defs.val.length := by
            intro key hk
            rw [hadded, List.mem_append, List.mem_singleton] at hk
            exact hk.elim (hTrace.inRange key) (fun he => he.symm ▸ hkey)
          step with Slice.index_usize_spec defs current hkey as ⟨expr, he⟩
          have hsrc := hP current.val
          rw [List.getElem?_eq_getElem hkey, ← he] at hsrc
          step with inspect_body_spec hsrc as ⟨kind, hk⟩
          cases kind with
          | Zero =>
            simp only [demand_alias.empty, bind_ok, WP.spec_ok]
            have hz : classify (P.body (names current.val)) = .zero := hk.symm
            have hcount : added.len.val = added.val.length := by scalar_tac
            exact ⟨hcount, ⟨hdist, hdense, hwithin, chain.val, current, hadded, hTrace.path, hz⟩,
              hTrace.path.zero_empty hz⟩
          | Alias target =>
            rw [WP.spec_ok]
            have hnext := hIndex.advance current chain.len hkey hpos
            have hseenNew : SeenAt (put (some chain.len)).val added.val defs.val.length := by
              rw [hPut, Vec.set_val_eq, hadded]
              exact hnext
            have hpath : Path P (encodeName names) start added.val target := by
              rw [hadded]
              exact hTrace.path.advance hk.symm
            have hdecr : fuel.val - added.val.length < fuel.val - chain.val.length := by omega
            exact ⟨⟨hseenNew, ⟨hpath, hdist, hdense⟩, hwithin⟩, hdecr⟩
          | Other =>
            rw [WP.spec_ok]
            have hcount : added.len.val = chain.val.length + 1 := by scalar_tac
            have hcountFuel : added.len.val ≤ fuel.val := by scalar_tac
            exact ⟨chain.val, current, hTrace, hkey, hfresh, hk.symm, hcount, hcountFuel⟩
  · exact ⟨hi, ⟨.initial, by simp [Vec.new], by simp [Vec.new]⟩, by simp [Vec.new]⟩

/-- A call gets the checked traversal unless the dense index itself exceeds
    capacity. Other source expressions never inspect a definition. -/
def ObservationAt (P : Program) (names : Nat → Name) (size capacity fuel : Nat) (source : Rel)
    (out : demand_alias.Observation) : Prop :=
  match source with
  | .call targetName => ∃ start : Usize, targetName = names start.val ∧
      if size ≤ capacity then CallResultAt P names size fuel start out
      else out.outcome = .CapacityLimit ∧ out.inspected.val = 0
  | _ => out.outcome = .Unsupported ∧ out.inspected.val = 0

/-- Each exact Empty emission is for the original program and original query,
    with the exact count of bodies inspected. All other outcomes retain their
    distinct conditions under the same immutable source representation. -/
theorem try_close_spec (arena : store.Store) (defs : Slice eval.Expr) (P : Program)
    (hP : ProgramAt nm names arena defs P) (query : eval.Expr) (source : Rel)
    (hq : ExprAt nm names arena query source) (capacity fuel : Usize) :
    demand_alias.try_close defs query capacity fuel ⦃ out =>
      ObservationAt P names defs.val.length capacity.val fuel.val source out ⦄ := by
  cases hq with
  | zero | span _ | or _ _ | seq _ _ | and _ _ | conv _ =>
    exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | call start =>
    unfold demand_alias.try_close
    dsimp only
    split
    · rename_i hex
      have hex' : ¬ defs.val.length ≤ capacity.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨start, rfl, by simp [hex']⟩
    · rename_i hok
      have hok' : defs.val.length ≤ capacity.val := by scalar_tac
      step with init_spec defs as ⟨table, hlen, hall⟩
      step with walk_spec arena defs P hP fuel start table (SeenAt.initial table.val _ hlen hall)
        as ⟨out, hclosed⟩
      exact ⟨start, rfl, by simpa [hok'] using hclosed⟩

end RwLogVerified.DemandAlias
