import RwLogVerified.TreeAutomataNative

/-!
# Reachable native tree-automaton states

The discovery queue grows only at its end. Processing a state attempts both
orders with each earlier state and then the diagonal. Reaching the end
therefore means that every ordered pair of reachable states was processed.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.TreeAutomataNative

open RwLog.Optimized.TreeAutomata (Automaton freshSymbol freshSymbol_not_mem)

variable {nm : Option Nat → Sym}

private theorem contains_loop_spec (states : Slice Usize) (state index : Usize)
    (hi : index.val ≤ states.val.length) (hp : state ∉ states.val.take index.val) :
    tree_automata.contains_state_loop states state index ⦃ result =>
      result = true ↔ state ∈ states.val ⦄ := by
  unfold tree_automata.contains_state_loop
  apply loop.spec_decr_nat (fun index : Usize => states.val.length - index.val)
    (fun index => index.val ≤ states.val.length ∧ state ∉ states.val.take index.val)
  · intro index ⟨hi, hp⟩
    unfold tree_automata.contains_state_loop.body
    dsimp only
    split
    · have hidx : index.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states index hidx as ⟨other, hother⟩
      split
      · rename_i he
        have hm : state ∈ states.val := (hother.symm.trans he) ▸ List.getElem_mem hidx
        exact (WP.spec_ok _).mpr (by simp [hm])
      · rename_i hne
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hv : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hv, List.take_succ_eq_append_getElem hidx, ← hother, List.mem_append, List.mem_singleton]
        exact fun h => h.elim hp (fun he => hne he.symm)
    · have he : index.val = states.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr (by simp [hp])
  · exact ⟨hi, hp⟩

theorem contains_state_spec (states : Slice Usize) (state : Usize) :
    tree_automata.contains_state states state ⦃ result => result = true ↔ state ∈ states.val ⦄ := by
  unfold tree_automata.contains_state
  exact contains_loop_spec states state 0#usize (by simp) (by simp)

def Known (machine : Machine) (hv : Valid machine) (states : List Usize) : Prop :=
  states.Nodup ∧ ∀ state ∈ states, ∃ term, state.val = ((model nm machine hv).run term).val

theorem Known.bound {machine : Machine} {hv : Valid machine} {states : List Usize}
    (h : Known (nm := nm) machine hv states) {state : Usize} (hm : state ∈ states) :
    state.val < machine.accepting.val.length := by
  obtain ⟨term, he⟩ := h.2 state hm
  rw [he]
  exact ((model nm machine hv).run term).isLt

theorem Known.length_le {machine : Machine} {hv : Valid machine} {states : List Usize}
    (h : Known (nm := nm) machine hv states) : states.length ≤ machine.accepting.val.length := by
  have hn : (states.map UScalar.val).Nodup := by
    apply h.1.map
    intro left right he
    exact UScalar.eq_of_val_eq he
  have hs : (states.map UScalar.val).toFinset ⊆ Finset.range machine.accepting.val.length := by
    intro value hm
    obtain ⟨state, hstate, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact Finset.mem_range.mpr (h.bound hstate)
  have hc := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup hn] using hc

theorem record_spec (machine : Machine) (hv : Valid machine) (states : Vec Usize) (state : Usize)
    (hknown : Known (nm := nm) machine hv states.val)
    (hwitness : ∃ term, state.val = ((model nm machine hv).run term).val) :
    tree_automata.record states state ⦃ out =>
      states.val <+: out.val ∧ state ∈ out.val ∧ Known (nm := nm) machine hv out.val ⦄ := by
  unfold tree_automata.record
  step with contains_state_spec states.deref state as ⟨found, hfound⟩
  have hslice : states.deref.val = states.val := by simp [Vec.deref]
  rw [hslice] at hfound
  split
  · rename_i hok
    exact (WP.spec_ok _).mpr ⟨List.prefix_refl _, hfound.mp hok, hknown⟩
  · rename_i hno
    have hfresh : state ∉ states.val := hno ∘ hfound.mpr
    have hmore : Known (nm := nm) machine hv (states.val ++ [state]) := by
      refine ⟨?_, ?_⟩
      · rw [← List.concat_eq_append, List.nodup_concat]
        exact ⟨hfresh, hknown.1⟩
      · intro id hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hknown.2 id hm
        · obtain rfl := List.mem_singleton.mp hm
          exact hwitness
    have hspace : states.val.length < Usize.max := by
      have hn := hmore.length_le
      have hb : machine.accepting.val.length ≤ Usize.max := by scalar_tac
      simp only [List.length_append, List.length_singleton] at hn
      omega
    step with Vec.push_spec states state hspace as ⟨out, hout⟩
    rw [hout]
    exact ⟨List.prefix_append _ _, by simp, hmore⟩

private theorem find_symbol_row {rows : List SymbolRow} {row : SymbolRow}
    (hn : (rows.map tree_automata.SymbolRow.symbol).Nodup) (hm : row ∈ rows) :
    (rows.find? fun entry => entry.symbol == row.symbol) = some row := by
  induction rows with
  | nil => simp at hm
  | cons entry tail ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hm with he | ht
    · subst entry
      simp
    · have hne : entry.symbol ≠ row.symbol :=
        fun he => hhead (he.symm ▸ List.mem_map.mpr ⟨row, ht, rfl⟩)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne, ih htail ht]

private theorem symbol_row_reached (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (row : SymbolRow) (h : row ∈ machine.symbols.val) :
    ∃ term, row.destination.val = ((model nm machine hv).run term).val := by
  refine ⟨.sym (nameOf nm row), ?_⟩
  change row.destination.val = ((model nm machine hv).symbol (nm (some row.symbol.val))).val
  rw [← symbol_model hnm machine hv row.symbol]
  simp [lookupSymbol, find_symbol_row hv.symbols.distinct h]

structure SeedsIn (machine : Machine) (states : List Usize) : Prop where
  default : machine.default ∈ states
  symbols : ∀ row ∈ machine.symbols.val, row.destination ∈ states

theorem SeedsIn.mono {machine : Machine} {states more : List Usize} (h : SeedsIn machine states)
    (incl : states ⊆ more) : SeedsIn machine more :=
  ⟨incl h.default, fun row hm => incl (h.symbols row hm)⟩

private theorem seeds_loop_spec (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (states : Vec Usize) (index : Usize)
    (hi : index.val ≤ machine.symbols.val.length)
    (hknown : Known (nm := nm) machine hv states.val) (hd : machine.default ∈ states.val)
    (hprefix : ∀ row ∈ machine.symbols.val.take index.val, row.destination ∈ states.val) :
    tree_automata.seeds_loop machine.symbols states index ⦃ result =>
      Known (nm := nm) machine hv result.val ∧ SeedsIn machine result.val ⦄ := by
  unfold tree_automata.seeds_loop
  apply loop.spec_decr_nat (fun cursor : Vec Usize × Usize => machine.symbols.val.length - cursor.2.val)
    (fun cursor => cursor.2.val ≤ machine.symbols.val.length ∧
      Known (nm := nm) machine hv cursor.1.val ∧ machine.default ∈ cursor.1.val ∧
        ∀ row ∈ machine.symbols.val.take cursor.2.val, row.destination ∈ cursor.1.val)
  · rintro ⟨states, index⟩ ⟨hi, hknown, hd, hp⟩
    unfold tree_automata.seeds_loop.body
    dsimp only at hi hknown hd hp ⊢
    split
    · have hidx : index.val < machine.symbols.val.length := by scalar_tac
      step with Slice.index_usize_spec machine.symbols index hidx as ⟨row, hrow⟩
      have hmem : row ∈ machine.symbols.val := by rw [hrow]; exact List.getElem_mem _
      step with record_spec machine hv states row.destination hknown (symbol_row_reached hnm machine hv row hmem)
        as ⟨out, hext, hnew, hknown'⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have hval : next.val = index.val + 1 := by scalar_tac
      refine ⟨by omega, hknown', hext.subset hd, ?_, by omega⟩
      rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
      intro other hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hext.subset (hp other hm)
      · obtain rfl := List.mem_singleton.mp hm
        exact hnew
    · have he : index.val = machine.symbols.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr ⟨hknown, hd, hp⟩
  · exact ⟨hi, hknown, hd, hprefix⟩

theorem seeds_spec (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine) :
    tree_automata.seeds machine.symbols machine.default ⦃ states =>
      Known (nm := nm) machine hv states.val ∧ SeedsIn machine states.val ⦄ := by
  unfold tree_automata.seeds
  have hpos : 0 < Usize.max := by
    have hb := hv.default
    scalar_tac
  step with Vec.push_spec (Vec.new Usize) machine.default (by simpa using hpos)
    as ⟨initial, hinitial⟩
  have hs : initial.val = [machine.default] := by simpa using hinitial
  have hg : Known (nm := nm) machine hv initial.val := by
    refine ⟨by simp [hs], ?_⟩
    intro state hm
    obtain rfl : state = machine.default := by simpa [hs] using hm
    let symbol := freshSymbol (model nm machine hv).tracked
    refine ⟨.sym symbol, ?_⟩
    change machine.default.val = ((model nm machine hv).symbol symbol).val
    rw [(model nm machine hv).symbol_untracked (freshSymbol_not_mem _)]
    rfl
  exact seeds_loop_spec hnm machine hv initial 0#usize (by simp) hg (by simp [hs]) (by simp)

def rawApplication (machine : Machine) (left right : Usize) : Option Usize :=
  machine.application.val[left.val * machine.accepting.val.length + right.val]?

def PairIn (machine : Machine) (states : List Usize) (left right : Usize) : Prop :=
  ∃ next ∈ states, rawApplication machine left right = some next

theorem PairIn.mono {machine : Machine} {states more : List Usize} {left right : Usize}
    (h : PairIn machine states left right) (incl : states ⊆ more) :
    PairIn machine more left right := by
  obtain ⟨state, hs, he⟩ := h
  exact ⟨state, incl hs, he⟩

private theorem record_application_spec (machine : Machine) (hv : Valid machine)
    (states : Vec Usize) (left right result : Usize)
    (hk : Known (nm := nm) machine hv states.val)
    (hl : left ∈ states.val) (hr : right ∈ states.val)
    (he : result.val = (applicationAt machine hv ⟨left.val, hk.bound hl⟩ ⟨right.val, hk.bound hr⟩).val) :
    tree_automata.record states result ⦃ out =>
      states.val <+: out.val ∧ Known (nm := nm) machine hv out.val ∧
        PairIn machine out.val left right ⦄ := by
  let l : State machine := ⟨left.val, hk.bound hl⟩
  let r : State machine := ⟨right.val, hk.bound hr⟩
  obtain ⟨leftTerm, hleft⟩ := hk.2 left hl
  obtain ⟨rightTerm, hright⟩ := hk.2 right hr
  have hfl : l = (model nm machine hv).run leftTerm := Fin.ext hleft
  have hfr : r = (model nm machine hv).run rightTerm := Fin.ext hright
  have hw : result.val = ((model nm machine hv).run (.app leftTerm rightTerm)).val := by
    change result.val = (applicationAt machine hv ((model nm machine hv).run leftTerm)
      ((model nm machine hv).run rightTerm)).val
    change result.val = (applicationAt machine hv l r).val at he
    simpa only [hfl, hfr] using he
  refine WP.spec_mono (record_spec machine hv states result hk ⟨.app leftTerm rightTerm, hw⟩) ?_
  intro out ho
  refine ⟨ho.1, ho.2.2, result, ho.2.1, ?_⟩
  unfold rawApplication
  have hidx := application_index_lt machine hv l r
  rw [List.getElem?_eq_getElem hidx]
  have heq : machine.application.val[left.val * machine.accepting.val.length + right.val]'hidx =
      result := UScalar.eq_of_val_eq he.symm
  rw [heq]

def Linked (machine : Machine) (states : List Usize) (pivot : Usize) (partners : List Usize) : Prop :=
  ∀ partner ∈ partners, PairIn machine states pivot partner ∧ PairIn machine states partner pivot

def Expanded (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (base : List Usize) (cursor budget : Usize) (out : Vec Usize) (advanced : Bool)
    (remaining : Usize) : Prop :=
  advanced = true →
    base <+: out.val ∧ Known (nm := nm) machine hv out.val ∧
      remaining.val + (2 * cursor.val + 1) = budget.val ∧
        ∀ h : cursor.val < base.length, Linked machine out.val base[cursor.val] (base.take (cursor.val + 1))

private theorem expand_loop_spec (machine : Machine) (hv : Valid machine)
    (base : List Usize) (states : Vec Usize) (cursor budget work state earlier : Usize)
    (hcursor : cursor.val < base.length) (hs : state = base[cursor.val])
    (hprefix : base <+: states.val) (hk : Known (nm := nm) machine hv states.val)
    (hearlier : earlier.val ≤ cursor.val) (hwork : work.val + 2 * earlier.val = budget.val)
    (hlinked : Linked machine states.val state (base.take earlier.val)) :
    tree_automata.expand_loop machine.application machine.accepting.len states cursor work state earlier
      ⦃ result => Expanded nm machine hv base cursor budget result.2.2 result.1 result.2.1 ⦄ := by
  unfold tree_automata.expand_loop
  apply loop.spec_decr_nat (fun config : Vec Usize × Usize × Usize => cursor.val - config.2.2.val)
    (fun config => base <+: config.1.val ∧ Known (nm := nm) machine hv config.1.val ∧
      config.2.2.val ≤ cursor.val ∧ config.2.1.val + 2 * config.2.2.val = budget.val ∧
        Linked machine config.1.val state (base.take config.2.2.val))
  · rintro ⟨states, work, earlier⟩ ⟨hprefix, hk, hearlier, hwork, hlinked⟩
    unfold tree_automata.expand_loop.body
    dsimp only at hprefix hk hearlier hwork hlinked ⊢
    have hm : state ∈ states.val := hprefix.subset (hs.symm ▸ List.getElem_mem hcursor)
    split
    · have he : earlier.val < cursor.val := by scalar_tac
      have hb : earlier.val < base.length := he.trans hcursor
      have hidx : earlier.val < states.val.length := hb.trans_le hprefix.length_le
      split
      · exact (WP.spec_ok _).mpr (by simp [Expanded])
      · step with Vec.index_usize_spec states earlier hidx as ⟨partner, hp⟩
        have hbase : partner = base[earlier.val] := hp.trans (hprefix.getElem hb).symm
        have hmp : partner ∈ states.val := hprefix.subset (hbase.symm ▸ List.getElem_mem hb)
        step with application_state_spec machine hv state partner (hk.bound hm) (hk.bound hmp)
          as ⟨result, hresult⟩
        step with record_application_spec machine hv states state partner result hk hm hmp hresult
          as ⟨next, hstep, hkn, hleft⟩
        have hnextState := hstep.subset hm
        have hnextPartner := hstep.subset hmp
        step with application_state_spec machine hv partner state (hkn.bound hnextPartner) (hkn.bound hnextState)
          as ⟨result, hresult⟩
        step with record_application_spec machine hv next partner state result hkn hnextPartner hnextState hresult
          as ⟨out, hout, hko, hright⟩
        step with Usize.sub_spec (x := work) (y := 2#usize) (by scalar_tac) as ⟨remaining, hremaining⟩
        step with Usize.add_spec (x := earlier) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
        have hext := hstep.trans hout
        have hrem : remaining.val + 2 = work.val := by scalar_tac
        have hval : after.val = earlier.val + 1 := by scalar_tac
        refine ⟨hprefix.trans hext, hko, by omega, by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hb, ← hbase]
        intro other hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨h₁, h₂⟩ := hlinked other hm
          exact ⟨h₁.mono hext.subset, h₂.mono hext.subset⟩
        · obtain rfl := List.mem_singleton.mp hm
          exact ⟨hleft.mono hout.subset, hright⟩
    · have he : earlier.val = cursor.val := by scalar_tac
      split
      · exact (WP.spec_ok _).mpr (by simp [Expanded])
      · step with application_state_spec machine hv state state (hk.bound hm) (hk.bound hm)
          as ⟨result, hresult⟩
        step with record_application_spec machine hv states state state result hk hm hm hresult
          as ⟨out, hout, hko, hd⟩
        step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨remaining, hremaining⟩
        have hrem : remaining.val + 1 = work.val := by scalar_tac
        change Expanded nm machine hv base cursor budget out true remaining
        intro _
        refine ⟨hprefix.trans hout, hko, by omega, ?_⟩
        intro _
        rw [← hs, List.take_succ_eq_append_getElem hcursor, ← hs]
        intro other hm
        rcases List.mem_append.mp hm with hm | hm
        · rw [he] at hlinked
          obtain ⟨h₁, h₂⟩ := hlinked other hm
          exact ⟨h₁.mono hout.subset, h₂.mono hout.subset⟩
        · obtain rfl := List.mem_singleton.mp hm
          exact ⟨hd, hd⟩
  · exact ⟨hprefix, hk, hearlier, hwork, hlinked⟩

theorem expand_spec (machine : Machine) (hv : Valid machine) (states : Vec Usize)
    (cursor budget : Usize) (hcursor : cursor.val < states.val.length)
    (hk : Known (nm := nm) machine hv states.val) :
    tree_automata.expand machine.application machine.accepting.len states cursor budget ⦃ result out =>
      Expanded nm machine hv states.val cursor budget out result.1 result.2 ⦄ := by
  unfold tree_automata.expand
  step with Vec.index_usize_spec states cursor hcursor as ⟨state, hstate⟩
  step with expand_loop_spec machine hv states.val states cursor budget budget state 0#usize
    hcursor hstate (List.prefix_refl _) hk (by simp) (by simp) (by simp [Linked])
    as ⟨advanced, remaining, out, he⟩
  exact he

private theorem slice_length_le {α : Type} (slice : Slice α) : slice.val.length ≤ Usize.max := by
  scalar_tac

private theorem usize_one_val : (1#usize).val = 1 := by scalar_tac

private def Rejects (machine : Machine) (states : List Usize) : Prop :=
  ∀ state ∈ states, machine.accepting.val[state.val]? = some false

private theorem rejecting_loop_spec (machine : Machine) (hv : Valid machine) (states : Slice Usize)
    (index : Usize) (hi : index.val ≤ states.val.length)
    (hk : Known (nm := nm) machine hv states.val)
    (hp : Rejects machine (states.val.take index.val)) :
    tree_automata.rejecting_loop machine.accepting states index ⦃ out =>
      out = true ↔ Rejects machine states.val ⦄ := by
  unfold tree_automata.rejecting_loop
  apply loop.spec_decr_nat (fun i : Usize => states.val.length - i.val)
    (fun i => i.val ≤ states.val.length ∧ Rejects machine (states.val.take i.val))
  · intro index ⟨hi, hp⟩
    unfold tree_automata.rejecting_loop.body
    dsimp only
    split
    · have hidx : index.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states index hidx as ⟨state, hstate⟩
      have hm : state ∈ states.val := by rw [hstate]; exact List.getElem_mem _
      have hb := hk.bound hm
      step with Slice.index_usize_spec machine.accepting state hb as ⟨accepted, haccepted⟩
      have hlookup : machine.accepting.val[state.val]? = some accepted :=
        (List.getElem?_eq_getElem hb).trans (congrArg some haccepted.symm)
      split
      · rename_i ha
        have hn : ¬ Rejects machine states.val := by
          intro h
          have he := h state hm
          rw [hlookup, ha] at he
          cases he
        exact (WP.spec_ok _).mpr (by simp [hn])
      · rename_i ha
        have hf : accepted = false := Bool.eq_false_of_not_eq_true ha
        have hnext := Nat.succ_le_of_lt (hidx.trans_le (slice_length_le states))
        step with Usize.add_spec (x := index) (y := 1#usize) hnext as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by simpa only [usize_one_val] using hn
        refine ⟨by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hidx, ← hstate]
        intro other hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact hp other hmem
        · obtain rfl := List.mem_singleton.mp hmem
          rw [hlookup, hf]
    · have he : index.val = states.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr (by simp [hp])
  · exact ⟨hi, hp⟩

private theorem rejecting_spec (machine : Machine) (hv : Valid machine) (states : Slice Usize)
    (hk : Known (nm := nm) machine hv states.val) :
    tree_automata.rejecting machine.accepting states ⦃ out => out = true ↔ Rejects machine states.val ⦄ := by
  unfold tree_automata.rejecting
  exact rejecting_loop_spec machine hv states 0#usize (by simp) hk (by simp [Rejects])

def ClosedOn (machine : Machine) (domain states : List Usize) : Prop :=
  ∀ left ∈ domain, ∀ right ∈ domain, PairIn machine states left right

private theorem next_closed {machine : Machine} {base out : List Usize} {cursor : Nat}
    (hcursor : cursor < base.length) (hext : base <+: out)
    (hb : ClosedOn machine (base.take cursor) base)
    (hnew : Linked machine out base[cursor] (base.take (cursor + 1))) :
    ClosedOn machine (out.take (cursor + 1)) out := by
  have htake : out.take (cursor + 1) = base.take (cursor + 1) := by
    obtain ⟨tail, rfl⟩ := hext
    exact List.take_append_of_le_length (by omega)
  rw [htake]
  intro left hl right hr
  have hleft := hl
  have hright := hr
  rw [List.take_succ_eq_append_getElem hcursor, List.mem_append, List.mem_singleton] at hl hr
  rcases hl with hl | rfl
  · rcases hr with hr | rfl
    · exact (hb left hl right hr).mono hext.subset
    · exact (hnew left hleft).2
  · exact (hnew right hright).1

private theorem every_run_known (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (states : List Usize) (hk : Known (nm := nm) machine hv states)
    (hseed : SeedsIn machine states) (hc : ClosedOn machine states states) (term : GTerm) :
    ∃ state ∈ states, state.val = ((model nm machine hv).run term).val := by
  induction term with
  | var impossible => nomatch impossible
  | sym symbol =>
    change ∃ state ∈ states, state.val = ((model nm machine hv).symbol symbol).val
    by_cases known : symbol ∈ (model nm machine hv).tracked
    · change symbol ∈ (machine.symbols.val.map (nameOf nm)).toFinset at known
      obtain ⟨row, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp known)
      refine ⟨row.destination, hseed.symbols row hm, ?_⟩
      change row.destination.val = ((model nm machine hv).symbol (nm (some row.symbol.val))).val
      rw [← symbol_model hnm machine hv row.symbol]
      simp [lookupSymbol, find_symbol_row hv.symbols.distinct hm]
    · refine ⟨machine.default, hseed.default, ?_⟩
      rw [(model nm machine hv).symbol_untracked known]
      rfl
  | app left right hl hr =>
    obtain ⟨l, hml, hvalL⟩ := hl
    obtain ⟨r, hmr, hvalR⟩ := hr
    obtain ⟨result, hresult, he⟩ := hc l hml r hmr
    let lhs : State machine := ⟨l.val, hk.bound hml⟩
    let rhs : State machine := ⟨r.val, hk.bound hmr⟩
    have heL : lhs = (model nm machine hv).run left := Fin.ext hvalL
    have heR : rhs = (model nm machine hv).run right := Fin.ext hvalR
    refine ⟨result, hresult, ?_⟩
    change result.val = (applicationAt machine hv ((model nm machine hv).run left)
      ((model nm machine hv).run right)).val
    rw [← heL, ← heR]
    unfold rawApplication at he
    rw [List.getElem?_eq_getElem (application_index_lt machine hv lhs rhs)] at he
    exact congrArg UScalar.val (Option.some.inj he).symm

private theorem rejecting_iff_empty (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (states : List Usize) (hk : Known (nm := nm) machine hv states)
    (hs : SeedsIn machine states) (hc : ClosedOn machine states states) :
    Rejects machine states ↔ (model nm machine hv).isEmpty = true := by
  rw [(model nm machine hv).isEmpty_iff]
  constructor
  · intro h term
    obtain ⟨id, hm, he⟩ := every_run_known hnm machine hv states hk hs hc term
    have out := h id hm
    rw [he, List.getElem?_eq_getElem ((model nm machine hv).run term).isLt] at out
    exact Option.some.inj out
  · intro h id hm
    obtain ⟨term, he⟩ := hk.2 id hm
    rw [he, List.getElem?_eq_getElem ((model nm machine hv).run term).isLt]
    exact congrArg some (h term)

private theorem exact_count (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (states : List Usize) (hk : Known (nm := nm) machine hv states)
    (hs : SeedsIn machine states) (hc : ClosedOn machine states states) :
    states.length = (model nm machine hv).reachable.card := by
  let reached := (model nm machine hv).reachable
  have hn : (states.map UScalar.val).Nodup :=
    hk.1.map fun _ _ => UScalar.eq_of_val_eq
  have he : (states.map UScalar.val).toFinset = reached.image Fin.val := by
    ext code
    rw [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨id, hm, rfl⟩
      obtain ⟨term, he⟩ := hk.2 id hm
      exact ⟨(model nm machine hv).run term, (Automaton.mem_reachable _ _).mpr ⟨term, rfl⟩, he.symm⟩
    · rintro ⟨state, hm, rfl⟩
      obtain ⟨term, rfl⟩ := (Automaton.mem_reachable _ _).mp hm
      exact every_run_known hnm machine hv states hk hs hc term
  have hcard := congrArg Finset.card he
  rw [List.toFinset_card_of_nodup hn, List.length_map,
    Finset.card_image_of_injective _ Fin.val_injective] at hcard
  exact hcard

def EmptyAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (pairLimit : Nat) : tree_automata.Emptiness → Prop
  | .Exact empty reached pairs => empty = (model nm machine hv).isEmpty ∧
      reached.val = (model nm machine hv).reachable.card ∧ pairs.val = reached.val ^ 2 ∧
        pairs.val ≤ pairLimit
  | .SeedLimit | .PairLimit => True

private theorem is_empty_loop_spec (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (pairLimit : Usize) (states : Vec Usize) (cursor work : Usize)
    (hcursor : cursor.val ≤ states.val.length) (hk : Known (nm := nm) machine hv states.val)
    (hs : SeedsIn machine states.val) (hc : ClosedOn machine (states.val.take cursor.val) states.val)
    (hwork : work.val + cursor.val ^ 2 = pairLimit.val) :
    tree_automata.is_empty_loop machine.application machine.accepting pairLimit states
      machine.accepting.len cursor work ⦃ result => EmptyAt nm machine hv pairLimit.val result ⦄ := by
  unfold tree_automata.is_empty_loop
  apply loop.spec_decr_nat
    (fun config : Vec Usize × Usize × Usize => machine.accepting.val.length - config.2.1.val)
    (fun config => config.2.1.val ≤ config.1.val.length ∧
      Known (nm := nm) machine hv config.1.val ∧ SeedsIn machine config.1.val ∧
      ClosedOn machine (config.1.val.take config.2.1.val) config.1.val ∧
        config.2.2.val + config.2.1.val ^ 2 = pairLimit.val)
  · rintro ⟨states, cursor, work⟩ ⟨hcursor, hk, hs, hc, hwork⟩
    unfold tree_automata.is_empty_loop.body
    dsimp only at hcursor hk hs hc hwork ⊢
    split
    · have hi : cursor.val < states.val.length := by scalar_tac
      step with expand_spec machine hv states cursor work hi hk
        as ⟨advanced, remaining, out, he⟩
      split
      · rename_i hadvanced
        obtain ⟨hprefix, hknown, hrem, hnew⟩ := he hadvanced
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = cursor.val + 1 := by scalar_tac
        have hlength := hprefix.length_le
        have hbound := hk.length_le
        refine ⟨by omega, hknown, hs.mono hprefix.subset, ?_, ?_, by omega⟩
        · rw [hval]
          exact next_closed hi hprefix hc (hnew hi)
        · rw [hval]
          have hsquare : (cursor.val + 1) ^ 2 = cursor.val ^ 2 + 2 * cursor.val + 1 := by ring
          rw [hsquare]
          omega
      · exact (WP.spec_ok _).mpr trivial
    · have he : cursor.val = states.val.length := by scalar_tac
      rw [he, List.take_length] at hc
      have hs' : states.deref.val = states.val := by simp [Vec.deref]
      have hk' : Known (nm := nm) machine hv states.deref.val := hs'.symm ▸ hk
      step with rejecting_spec machine hv states.deref hk' as ⟨empty, hempty⟩
      have hle : work.val ≤ pairLimit.val := by omega
      step with Usize.sub_spec (x := pairLimit) (y := work) hle as ⟨pairs, hpairs⟩
      have hcount := exact_count hnm machine hv states.val hk hs hc
      have hrejected : empty = true ↔ Rejects machine states.val := by
        simpa only [hs'] using hempty
      have hresult : empty = (model nm machine hv).isEmpty :=
        Bool.eq_iff_iff.mpr (hrejected.trans (rejecting_iff_empty hnm machine hv states.val hk hs hc))
      change EmptyAt nm machine hv pairLimit.val (.Exact empty states.len pairs)
      refine ⟨hresult, hcount, ?_, by omega⟩
      change pairs.val = states.val.length ^ 2
      rw [he] at hwork
      omega
  · exact ⟨hcursor, hk, hs, hc, hwork⟩

/-- The native answer equals emptiness in the complete open-signature
model. An exact result reports every reached state and the square of
their number in ordered application-transition attempts. -/
theorem is_empty_spec (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (seedLimit pairLimit : Usize) :
    tree_automata.is_empty machine seedLimit pairLimit ⦃ result =>
      EmptyAt nm machine hv pairLimit.val result ⦄ := by
  unfold tree_automata.is_empty
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · step with seeds_spec hnm machine hv as ⟨states, hk, hs⟩
    exact is_empty_loop_spec hnm machine hv pairLimit states 0#usize pairLimit
      (by simp) hk hs (by simp [ClosedOn]) (by simp)

structure ReachableContents (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (states : List Usize) : Prop where
  known : Known (nm := nm) machine hv states
  seeds : SeedsIn machine states
  closed : ClosedOn machine states states
  exact : ∀ state : State machine, (∃ code ∈ states, code.val = state.val) ↔
    state ∈ (model nm machine hv).reachable
  count : states.length = (model nm machine hv).reachable.card

private theorem exact_contents (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (states : List Usize) (hk : Known (nm := nm) machine hv states)
    (hs : SeedsIn machine states) (hc : ClosedOn machine states states) :
    ReachableContents nm machine hv states := by
  refine ⟨hk, hs, hc, ?_, exact_count hnm machine hv states hk hs hc⟩
  intro state
  rw [Automaton.mem_reachable]
  constructor
  · rintro ⟨code, hmem, he⟩
    obtain ⟨term, ht⟩ := hk.2 code hmem
    exact ⟨term, Fin.ext (ht.symm.trans he)⟩
  · rintro ⟨term, rfl⟩
    exact every_run_known hnm machine hv states hk hs hc term

/-- A completed traversal retains the finite set of productive states and
reports every attempted ordered application on that set. -/
def ReachabilityAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (seedLimit pairLimit : Nat) : tree_automata.Reachability → Prop
  | .Exact states pairs => ReachableContents nm machine hv states.val ∧
      machine.symbols.val.length < seedLimit ∧ pairs.val = states.val.length ^ 2 ∧ pairs.val ≤ pairLimit
  | .SeedLimit => seedLimit ≤ machine.symbols.val.length
  | .PairLimit => machine.symbols.val.length < seedLimit

private theorem reachable_states_loop_spec (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (seedLimit pairLimit : Usize) (states : Vec Usize) (cursor work : Usize)
    (hseed : machine.symbols.val.length < seedLimit.val)
    (hcursor : cursor.val ≤ states.val.length) (hk : Known (nm := nm) machine hv states.val)
    (hs : SeedsIn machine states.val) (hc : ClosedOn machine (states.val.take cursor.val) states.val)
    (hwork : work.val + cursor.val ^ 2 = pairLimit.val) :
    tree_automata.reachable_states_loop machine.application pairLimit states
      machine.accepting.len cursor work ⦃ result => ReachabilityAt nm machine hv seedLimit.val pairLimit.val result ⦄ := by
  unfold tree_automata.reachable_states_loop
  apply loop.spec_decr_nat
    (fun config : Vec Usize × Usize × Usize => machine.accepting.val.length - config.2.1.val)
    (fun config => config.2.1.val ≤ config.1.val.length ∧
      Known (nm := nm) machine hv config.1.val ∧ SeedsIn machine config.1.val ∧
      ClosedOn machine (config.1.val.take config.2.1.val) config.1.val ∧
        config.2.2.val + config.2.1.val ^ 2 = pairLimit.val)
  · rintro ⟨states, cursor, work⟩ ⟨hcursor, hk, hs, hc, hwork⟩
    unfold tree_automata.reachable_states_loop.body
    dsimp only at hcursor hk hs hc hwork ⊢
    split
    · have hi : cursor.val < states.val.length := by scalar_tac
      step with expand_spec machine hv states cursor work hi hk
        as ⟨advanced, remaining, out, he⟩
      split
      · rename_i hadvanced
        obtain ⟨hprefix, hknown, hrem, hnew⟩ := he hadvanced
        step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = cursor.val + 1 := by scalar_tac
        have hlength := hprefix.length_le
        have hbound := hk.length_le
        refine ⟨by omega, hknown, hs.mono hprefix.subset, ?_, ?_, by omega⟩
        · rw [hval]
          exact next_closed hi hprefix hc (hnew hi)
        · rw [hval]
          have hsquare : (cursor.val + 1) ^ 2 = cursor.val ^ 2 + 2 * cursor.val + 1 := by ring
          rw [hsquare]
          omega
      · exact (WP.spec_ok _).mpr (by simp [ReachabilityAt, hseed])
    · have he : cursor.val = states.val.length := by scalar_tac
      rw [he, List.take_length] at hc
      have hle : work.val ≤ pairLimit.val := by omega
      step with Usize.sub_spec (x := pairLimit) (y := work) hle as ⟨pairs, hpairs⟩
      refine ⟨exact_contents hnm machine hv _ hk hs hc, hseed, ?_, by omega⟩
      rw [he] at hwork
      omega
  · exact ⟨hcursor, hk, hs, hc, hwork⟩

theorem reachable_states_spec (hnm : Function.Injective nm) (machine : Machine)
    (hv : Valid machine) (seedLimit pairLimit : Usize) :
    tree_automata.reachable_states machine seedLimit pairLimit ⦃ result =>
      ReachabilityAt nm machine hv seedLimit.val pairLimit.val result ⦄ := by
  unfold tree_automata.reachable_states
  dsimp only
  split
  · have hseed : seedLimit.val ≤ machine.symbols.val.length := by scalar_tac
    exact (WP.spec_ok _).mpr hseed
  · have hseed : machine.symbols.val.length < seedLimit.val := by scalar_tac
    step with seeds_spec hnm machine hv as ⟨states, hk, hs⟩
    exact reachable_states_loop_spec hnm machine hv seedLimit pairLimit states 0#usize pairLimit
      hseed (by simp) hk hs (by simp [ClosedOn]) (by simp)

end RwLogVerified.TreeAutomataNative
