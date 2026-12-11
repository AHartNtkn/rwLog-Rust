import RwLog.Optimized.TreeAutomata
import RwLogVerified.FinitePlanHelpers
import RwLogVerified.RootBoundary
import RwLogVerified.WordGrammarNative

/-!
# Native tree automata

Checked immutable views supply the symbol partition and every dense
application transition. Runtime Store traversal evaluates the same
bottom-up state function as the source model.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog

namespace RwLogVerified.TreeAutomataNative

open RwLog.Optimized.TreeAutomata (Automaton)
open FinitePlan (GroundAt)
open RootBoundary (UnchangedWithin inspect_spec)

variable {nm : Option Nat → Sym}

abbrev Machine := tree_automata.Machine
abbrev SymbolRow := tree_automata.SymbolRow

structure SymbolsAt (rows : List SymbolRow) (states : Nat) : Prop where
  bounds : ∀ row ∈ rows, row.destination.val < states
  distinct : (rows.map tree_automata.SymbolRow.symbol).Nodup

structure Valid (machine : Machine) : Prop where
  default : machine.default.val < machine.accepting.val.length
  shape : machine.application.val.length = machine.accepting.val.length * machine.accepting.val.length
  symbols : SymbolsAt machine.symbols.val machine.accepting.val.length
  applications : ∀ destination ∈ machine.application.val, destination.val < machine.accepting.val.length

abbrev State (machine : Machine) := Fin machine.accepting.val.length

private theorem valid_symbol_spec (row : SymbolRow) (previous : Option U32) (states : Usize) :
    tree_automata.valid_symbol row previous states ⦃ result =>
      result = true → row.destination.val < states.val ∧
        ∀ key, previous = some key → key.val < row.symbol.val ⦄ := by
  unfold tree_automata.valid_symbol
  split
  · exact (WP.spec_ok _).mpr (by simp)
  · have hb : row.destination.val < states.val := by scalar_tac
    cases previous with
    | none => exact (WP.spec_ok _).mpr (fun _ => ⟨hb, by simp⟩)
    | some key =>
      apply (WP.spec_ok _).mpr
      intro hok
      refine ⟨hb, ?_⟩
      intro other he
      have heq := Option.some.inj he
      subst other
      scalar_tac

private def PreviousAt (rows : List SymbolRow) (previous : Option U32) : Prop :=
  ∀ row ∈ rows, ∃ key, previous = some key ∧ row.symbol.val ≤ key.val

private theorem extend_symbols {rows : List SymbolRow} {previous : Option U32}
    {row : SymbolRow} {n : Nat} (hp : SymbolsAt rows n) (ho : PreviousAt rows previous)
    (hb : row.destination.val < n)
    (hnew : ∀ key, previous = some key → key.val < row.symbol.val) :
    SymbolsAt (rows ++ [row]) n ∧ PreviousAt (rows ++ [row]) (some row.symbol) := by
  have hlt (entry : SymbolRow) (h : entry ∈ rows) : entry.symbol.val < row.symbol.val := by
    obtain ⟨key, hk, hle⟩ := ho entry h
    exact hle.trans_lt (hnew key hk)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro entry hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hp.bounds entry hm
    · obtain rfl := List.mem_singleton.mp hm
      exact hb
  · rw [List.map_append, List.map_singleton, ← List.concat_eq_append, List.nodup_concat]
    refine ⟨?_, hp.distinct⟩
    intro hm
    obtain ⟨entry, hm, he⟩ := List.mem_map.mp hm
    have := hlt entry hm
    rw [he] at this
    exact (Nat.lt_irrefl _ this)
  · intro entry hm
    refine ⟨row.symbol, rfl, ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (hlt entry hm).le
    · obtain rfl := List.mem_singleton.mp hm
      exact le_rfl

private theorem valid_symbols_loop_spec (rows : Slice SymbolRow) (states index : Usize)
    (previous : Option U32) (hi : index.val ≤ rows.val.length)
    (hprefix : SymbolsAt (rows.val.take index.val) states.val)
    (hprev : PreviousAt (rows.val.take index.val) previous) :
    tree_automata.valid_symbols_loop rows states index previous ⦃ result =>
      result = true → SymbolsAt rows.val states.val ⦄ := by
  unfold tree_automata.valid_symbols_loop
  apply loop.spec_decr_nat (fun cursor : Usize × Option U32 => rows.val.length - cursor.1.val)
    (fun cursor => cursor.1.val ≤ rows.val.length ∧
      SymbolsAt (rows.val.take cursor.1.val) states.val ∧
        PreviousAt (rows.val.take cursor.1.val) cursor.2)
  · rintro ⟨index, previous⟩ ⟨hi, hp, hprev⟩
    unfold tree_automata.valid_symbols_loop.body
    dsimp only at hi hp hprev ⊢
    split
    · have hidx : index.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows index hidx as ⟨row, hrow⟩
      step with valid_symbol_spec row previous states as ⟨ok, hok⟩
      split
      · rename_i hchecked
        obtain ⟨hb, hnext⟩ := hok hchecked
        obtain ⟨hs, hl⟩ := extend_symbols hp hprev hb hnext
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
          exact hs
        · rw [hval, List.take_succ_eq_append_getElem hidx, ← hrow]
          exact hl
      · exact (WP.spec_ok _).mpr (by simp)
    · have he : index.val = rows.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr (fun _ => hp)
  · exact ⟨hi, hprefix, hprev⟩

theorem valid_symbols_spec (rows : Slice SymbolRow) (states : Usize) :
    tree_automata.valid_symbols rows states ⦃ result =>
      result = true → SymbolsAt rows.val states.val ⦄ := by
  unfold tree_automata.valid_symbols
  exact valid_symbols_loop_spec rows states 0#usize none (by simp)
    ⟨by simp, by simp⟩ (by simp [PreviousAt])

private theorem valid_application_loop_spec (rows : Slice Usize) (states index : Usize)
    (hi : index.val ≤ rows.val.length)
    (hp : ∀ destination ∈ rows.val.take index.val, destination.val < states.val) :
    tree_automata.valid_application_loop rows states index ⦃ result =>
      result = true → ∀ destination ∈ rows.val, destination.val < states.val ⦄ := by
  unfold tree_automata.valid_application_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.val.length - i.val)
    (fun i => i.val ≤ rows.val.length ∧
      ∀ destination ∈ rows.val.take i.val, destination.val < states.val)
  · intro index ⟨hi, hp⟩
    unfold tree_automata.valid_application_loop.body
    dsimp only
    split
    · have hidx : index.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows index hidx as ⟨state, hstate⟩
      split
      · exact (WP.spec_ok _).mpr (by simp)
      · have hb : state.val < states.val := by scalar_tac
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hval, List.take_succ_eq_append_getElem hidx, ← hstate]
        intro other hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hp other hm
        · obtain rfl := List.mem_singleton.mp hm
          exact hb
    · have he : index.val = rows.val.length := by scalar_tac
      rw [he, List.take_length] at hp
      exact (WP.spec_ok _).mpr (fun _ => hp)
  · exact ⟨hi, hp⟩

theorem valid_application_spec (rows : Slice Usize) (states : Usize) :
    tree_automata.valid_application rows states ⦃ result =>
      result = true → ∀ destination ∈ rows.val, destination.val < states.val ⦄ := by
  unfold tree_automata.valid_application
  exact valid_application_loop_spec rows states 0#usize (by simp) (by simp)

private theorem max_states_spec : tree_automata.MAX_STATES
    ⦃ limit => limit.val = WordGrammarNative.maxRows ⦄ := by
  unfold tree_automata.MAX_STATES
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hmax⟩
  have hbits : core.num.Usize.BITS.val = System.Platform.numBits := by simp [core.num.Usize.BITS]
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rw [hbits]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [UScalar.max_USize_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  have hv : bits.val = System.Platform.numBits := hcast.trans hbits
  have hnz : bits.val ≠ 0 := by rw [hv]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := bits) hnz as ⟨limit, hlimit⟩
  have hm : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hmax
  rw [hlimit, hm, hv, WordGrammarNative.maxRows]

def ValidationAt (symbols : Slice SymbolRow) (default : Usize) (application : Slice Usize)
    (accepting : Slice Bool) : core.result.Result Machine tree_automata.TableError → Prop
  | .Ok machine => machine = ⟨symbols, default, application, accepting⟩ ∧ Valid machine
  | .Err _ => True

theorem validate_spec (symbols : Slice SymbolRow) (default : Usize) (application : Slice Usize)
    (accepting : Slice Bool) (symbolLimit stateLimit : Usize) :
    tree_automata.validate symbols default application accepting symbolLimit stateLimit ⦃ result =>
      ValidationAt symbols default application accepting result ⦄ := by
  unfold tree_automata.validate
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · split
    · exact (WP.spec_ok _).mpr trivial
    · step with max_states_spec as ⟨maxStates, _⟩
      split
      · exact (WP.spec_ok _).mpr trivial
      · simp only [lift, bind_ok]
        have hmul := Usize.checked_mul_bv_spec accepting.len accepting.len
        cases cellCount : Usize.checked_mul accepting.len accepting.len with
        | none => exact (WP.spec_ok _).mpr trivial
        | some cells =>
          rw [cellCount] at hmul
          dsimp only at hmul ⊢
          split
          · exact (WP.spec_ok _).mpr trivial
          · have hd : default.val < accepting.val.length := by scalar_tac
            split
            · exact (WP.spec_ok _).mpr trivial
            · have hlen : application.val.length = accepting.val.length * accepting.val.length := by
                change application.len.val = accepting.len.val * accepting.len.val
                rw [← hmul.2.1]
                scalar_tac
              step with valid_symbols_spec symbols accepting.len as ⟨sok, hs⟩
              split
              · rename_i hsymbol
                step with valid_application_spec application accepting.len as ⟨aok, ha⟩
                split
                · rename_i happ
                  exact (WP.spec_ok _).mpr ⟨rfl, hd, hlen, hs hsymbol, ha happ⟩
                · exact (WP.spec_ok _).mpr trivial
              · exact (WP.spec_ok _).mpr trivial

def nameOf (nm : Option Nat → Sym) (row : SymbolRow) : Sym :=
  nm (some row.symbol.val)

private def atomAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (symbol : Sym) : State machine :=
  match h : machine.symbols.val.find? (fun row => nameOf nm row == symbol) with
  | none => ⟨machine.default.val, hv.default⟩
  | some row => ⟨row.destination.val, hv.symbols.bounds row (List.mem_of_find?_eq_some h)⟩

theorem application_index_lt (machine : Machine) (hv : Valid machine)
    (left right : State machine) :
    left.val * machine.accepting.val.length + right.val < machine.application.val.length := by
  rw [hv.shape]
  calc
    _ < left.val * machine.accepting.val.length + machine.accepting.val.length :=
      Nat.add_lt_add_left right.isLt _
    _ = (left.val + 1) * machine.accepting.val.length := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt left.isLt)

def applicationAt (machine : Machine) (hv : Valid machine) (left right : State machine) :
    State machine :=
  let index := left.val * machine.accepting.val.length + right.val
  let bound : index < machine.application.val.length := application_index_lt machine hv left right
  let destination := machine.application.val[index]
  ⟨destination.val, hv.applications destination (List.getElem_mem bound)⟩

/-- Decode the immutable native table over the entire source alphabet. -/
def model (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine) :
    Automaton (State machine) where
  tracked := (machine.symbols.val.map (nameOf nm)).toFinset
  atom
    | none => ⟨machine.default.val, hv.default⟩
    | some symbol => atomAt nm machine hv symbol.val
  apply := applicationAt machine hv
  accepting state := machine.accepting.val[state.val]

def lookupSymbol (rows : List SymbolRow) (default : Usize) (code : U32) : Usize :=
  ((rows.find? fun row => row.symbol == code).map tree_automata.SymbolRow.destination).getD default

private theorem symbol_state_loop_spec (rows : Slice SymbolRow) (default : Usize)
    (code : U32) (index : Usize) (hi : index.val ≤ rows.val.length) :
    tree_automata.symbol_state_loop rows default code index ⦃ result =>
      result = lookupSymbol (rows.val.drop index.val) default code ⦄ := by
  let expected := lookupSymbol (rows.val.drop index.val) default code
  change _ ⦃ result => result = expected ⦄
  unfold tree_automata.symbol_state_loop
  apply loop.spec_decr_nat (fun i : Usize => rows.val.length - i.val)
    (fun i => i.val ≤ rows.val.length ∧ lookupSymbol (rows.val.drop i.val) default code = expected)
  · intro index ⟨hi, he⟩
    unfold tree_automata.symbol_state_loop.body
    dsimp only
    split
    · have hidx : index.val < rows.val.length := by scalar_tac
      step with Slice.index_usize_spec rows index hidx as ⟨row, hrow⟩
      rw [List.drop_eq_getElem_cons hidx, ← hrow, lookupSymbol, List.find?_cons] at he
      split
      · rename_i hsym
        exact (WP.spec_ok _).mpr (by simpa [hsym] using he)
      · rename_i hsym
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hval : next.val = index.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hval]
        simpa [lookupSymbol, beq_eq_false_iff_ne.mpr hsym] using he
    · have hlen : index.val = rows.val.length := by scalar_tac
      rw [hlen, List.drop_length] at he
      exact (WP.spec_ok _).mpr he
  · exact ⟨hi, rfl⟩

theorem symbol_state_spec (rows : Slice SymbolRow) (default : Usize) (code : U32) :
    tree_automata.symbol_state rows default code ⦃ result =>
      result = lookupSymbol rows.val default code ⦄ := by
  unfold tree_automata.symbol_state
  simpa using symbol_state_loop_spec rows default code 0#usize (by simp)

private theorem symbol_predicate_eq (hnm : Function.Injective nm) (code : U32) :
    (fun row : SymbolRow => nameOf nm row == nm (some code.val)) =
      (fun row => row.symbol == code) := by
  funext row
  apply Bool.eq_iff_iff.mpr
  simp only [nameOf, beq_iff_eq, hnm.eq_iff, Option.some.injEq]
  exact ⟨fun h => UScalar.eq_of_val_eq h, fun h => congrArg UScalar.val h⟩

theorem symbol_model (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (code : U32) :
    (lookupSymbol machine.symbols.val machine.default code).val =
      ((model nm machine hv).symbol (nm (some code.val))).val := by
  have he := symbol_predicate_eq hnm code
  by_cases tracked : nm (some code.val) ∈ (model nm machine hv).tracked
  · rw [(model nm machine hv).symbol_tracked tracked]
    change (lookupSymbol machine.symbols.val machine.default code).val =
      (atomAt nm machine hv (nm (some code.val))).val
    unfold atomAt
    split
    · rename_i hnone
      rw [he] at hnone
      simp [lookupSymbol, hnone]
    · rename_i row hsome
      rw [he] at hsome
      simp [lookupSymbol, hsome]
  · rw [(model nm machine hv).symbol_untracked tracked]
    change (lookupSymbol machine.symbols.val machine.default code).val = machine.default.val
    have hnone : (machine.symbols.val.find? fun row => row.symbol == code) = none := by
      apply List.find?_eq_none.mpr
      intro row hm heq
      have hc : row.symbol = code := beq_iff_eq.mp heq
      apply tracked
      change nm (some code.val) ∈ (machine.symbols.val.map (nameOf nm)).toFinset
      rw [List.mem_toFinset]
      exact List.mem_map.mpr ⟨row, hm, by simp [nameOf, hc]⟩
    simp [lookupSymbol, hnone]

theorem application_state_spec (machine : Machine) (hv : Valid machine) (left right : Usize)
    (hl : left.val < machine.accepting.val.length) (hr : right.val < machine.accepting.val.length) :
    tree_automata.application_state machine.application machine.accepting.len left right ⦃ out =>
      out.val = (applicationAt machine hv ⟨left.val, hl⟩ ⟨right.val, hr⟩).val ⦄ := by
  unfold tree_automata.application_state
  have hb := application_index_lt machine hv ⟨left.val, hl⟩ ⟨right.val, hr⟩
  have hmul : left.val * machine.accepting.len.val ≤ Usize.max := by scalar_tac
  step with Usize.mul_spec (x := left) (y := machine.accepting.len) hmul as ⟨base, hbase⟩
  have hadd : base.val + right.val ≤ Usize.max := by scalar_tac
  step with Usize.add_spec (x := base) (y := right) hadd as ⟨index, hindex⟩
  have he : index.val = left.val * machine.accepting.val.length + right.val := by scalar_tac
  have hi : index.val < machine.application.val.length := he ▸ hb
  step with Slice.index_usize_spec machine.application index hi as ⟨out, hout⟩
  rw [hout]
  simp [applicationAt, he]

abbrev IsGround (nm : Option Nat → Sym) (arena : store.Store) (term : store.TermId) :=
  ∃ g, GroundAt nm arena.nodes.val term.val g

private theorem isGround_app {arena : store.Store} {term left right : store.TermId}
    (h : arena.nodes.val[term.val]? = some (.App left right)) :
    IsGround nm arena term ↔ IsGround nm arena left ∧ IsGround nm arena right := by
  constructor
  · rintro ⟨g, hg⟩
    cases hg with
    | sym hs => simp [h] at hs
    | app ha hl hr => rw [h] at ha; cases ha; exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
  · rintro ⟨⟨l, hl⟩, ⟨r, hr⟩⟩
    exact ⟨.app l r, .app h hl hr⟩

private theorem spent_visit {arena current : store.Store} {before remaining : Usize}
    (hwork : remaining.val + 1 = before.val) (hread : WordPlan.Reads arena current 1) :
    UnchangedWithin arena current before remaining :=
  ⟨by omega, hread.mono (by omega)⟩

def RunAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (arena : store.Store) (term : store.TermId) :
    core.result.Result Usize tree_automata.TermError → Prop
  | .Ok state => ∃ ground, GroundAt nm arena.nodes.val term.val ground ∧
      state.val = ((model nm machine hv).run ground).val
  | .Err .Malformed => ¬ IsGround nm arena term
  | .Err .VisitLimit | .Err .DepthLimit => True

private theorem run_spec_aux (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (n : Nat) :
    ∀ (arena : store.Store) (term : store.TermId) (depth visits : Usize),
      depth.val = n → Inv arena → Room arena visits.val →
      tree_automata.run machine arena term depth visits ⦃ result after =>
        UnchangedWithin arena after visits result.2 ∧ RunAt nm machine hv arena term result.1 ⦄ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro arena term depth visits hd hi hr
    rw [tree_automata.run]
    split
    · exact (WP.spec_ok _).mpr ⟨.refl _ hi _, trivial⟩
    · split
      · exact (WP.spec_ok _).mpr ⟨.refl _ hi _, trivial⟩
      · have hroom : Room arena 1 := hr.mono (by scalar_tac)
        step with Usize.sub_spec (x := visits) (y := 1#usize) (by scalar_tac) as ⟨remaining, hrem⟩
        step with inspect_spec arena term hi hroom as ⟨node, current, hnode, hread⟩
        have hcharged : UnchangedWithin arena current visits remaining := spent_visit (by scalar_tac) hread
        have malformed (hn : ∀ g, ¬ GroundAt nm arena.nodes.val term.val g) :
            UnchangedWithin arena current visits remaining ∧
              RunAt nm machine hv arena term (.Err .Malformed) :=
          ⟨hcharged, fun ⟨g, hg⟩ => hn g hg⟩
        cases node with
        | none =>
          refine (WP.spec_ok _).mpr (malformed ?_)
          intro g hg
          cases hg <;> simp_all
        | some node =>
          cases node with
          | V0 | VL | VR | Nil =>
            refine (WP.spec_ok _).mpr (malformed ?_)
            intro g hg
            cases hg <;> simp_all
          | Sym code =>
            step with symbol_state_spec machine.symbols machine.default code as ⟨state, hstate⟩
            exact ⟨hcharged, .sym (nm (some code.val)), .sym hnode.symm,
              (congrArg UScalar.val hstate).trans (symbol_model hnm machine hv code)⟩
          | App left right =>
            have hnode := hnode.symm
            step with Usize.sub_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨less, hless⟩
            have hlt : less.val < n := by scalar_tac
            step with ih less.val hlt current left less remaining rfl hread.inv (hcharged.room hr)
              as ⟨leftAnswer, leftRemaining, afterLeft, leftRead, hleft⟩
            have hreadLeft := hcharged.trans leftRead
            cases leftAnswer with
            | Err error =>
              cases error with
              | VisitLimit | DepthLimit => exact (WP.spec_ok _).mpr ⟨hreadLeft, trivial⟩
              | Malformed =>
                refine (WP.spec_ok _).mpr ⟨hreadLeft, ?_⟩
                have hbad : ¬ IsGround nm arena left := by
                  simpa only [RunAt, IsGround, hread.nodes] using hleft
                exact fun whole => hbad ((isGround_app hnode).mp whole).1
            | Ok leftState =>
              obtain ⟨l, hl, hsl⟩ := hleft
              step with ih less.val hlt afterLeft right less leftRemaining rfl hreadLeft.2.inv
                (hreadLeft.room hr) as ⟨rightAnswer, rightRemaining, afterRight, rightRead, hright⟩
              have hreadRight := hreadLeft.trans rightRead
              cases rightAnswer with
              | Err error =>
                cases error with
                | VisitLimit | DepthLimit => exact (WP.spec_ok _).mpr ⟨hreadRight, trivial⟩
                | Malformed =>
                  refine (WP.spec_ok _).mpr ⟨hreadRight, ?_⟩
                  have hbad : ¬ IsGround nm arena right := by
                    simpa only [RunAt, IsGround, hreadLeft.2.nodes] using hright
                  exact fun whole => hbad ((isGround_app hnode).mp whole).2
              | Ok rightState =>
                obtain ⟨r, hg, hsr⟩ := hright
                have hbl : leftState.val < machine.accepting.val.length :=
                  hsl ▸ ((model nm machine hv).run l).isLt
                have hbr : rightState.val < machine.accepting.val.length :=
                  hsr ▸ ((model nm machine hv).run r).isLt
                step with application_state_spec machine hv leftState rightState hbl hbr
                  as ⟨state, hstate⟩
                have hfl : (⟨leftState.val, hbl⟩ : State machine) = (model nm machine hv).run l :=
                  Fin.ext hsl
                have hfr : (⟨rightState.val, hbr⟩ : State machine) = (model nm machine hv).run r :=
                  Fin.ext hsr
                refine ⟨hreadRight, .app l r, .app hnode (hread.nodes ▸ hl) (hreadLeft.2.nodes ▸ hg), ?_⟩
                rw [hstate, hfl, hfr]
                rfl

theorem run_spec (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (arena : store.Store) (term : store.TermId) (depth visits : Usize)
    (hi : Inv arena) (hr : Room arena visits.val) :
    tree_automata.run machine arena term depth visits ⦃ result after =>
      UnchangedWithin arena after visits result.2 ∧ RunAt nm machine hv arena term result.1 ⦄ :=
  run_spec_aux hnm machine hv depth.val arena term depth visits rfl hi hr

def AcceptsAt (nm : Option Nat → Sym) (machine : Machine) (hv : Valid machine)
    (arena : store.Store) (term : store.TermId) :
    core.result.Result Bool tree_automata.TermError → Prop
  | .Ok accepted => ∃ ground, GroundAt nm arena.nodes.val term.val ground ∧
      accepted = (model nm machine hv).accepts ground
  | .Err .Malformed => ¬ IsGround nm arena term
  | .Err .VisitLimit | .Err .DepthLimit => True

theorem accepts_spec (hnm : Function.Injective nm) (machine : Machine) (hv : Valid machine)
    (arena : store.Store) (term : store.TermId) (visits : Usize)
    (hi : Inv arena) (hr : Room arena visits.val) :
    tree_automata.accepts machine arena term visits ⦃ result after =>
      UnchangedWithin arena after visits result.2 ∧ AcceptsAt nm machine hv arena term result.1 ⦄ := by
  unfold tree_automata.accepts
  step with run_spec hnm machine hv arena term tree_automata.DEPTH_LIMIT visits hi hr
    as ⟨answer, remaining, current, hread, he⟩
  cases answer with
  | Err error => cases error <;> exact (WP.spec_ok _).mpr ⟨hread, he⟩
  | Ok state =>
    obtain ⟨ground, hg, hstate⟩ := he
    have hb : state.val < machine.accepting.val.length :=
      hstate ▸ ((model nm machine hv).run ground).isLt
    step with Slice.index_usize_spec machine.accepting state hb as ⟨accepted, haccepted⟩
    refine ⟨hread, ground, hg, ?_⟩
    rw [haccepted]
    change machine.accepting.val[state.val] = machine.accepting.val[((model nm machine hv).run ground).val]
    simp only [hstate]

end RwLogVerified.TreeAutomataNative
