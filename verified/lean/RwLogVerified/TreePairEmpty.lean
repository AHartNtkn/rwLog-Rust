import RwLogVerified.TreePair
import RwLogVerified.TreeAutomataReach
import RwLog.Optimized.TreePairEmpty

/-! # Exact native emptiness over a checked common tree transition layout -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.TreePairEmpty

open RwLog.Optimized.TreePair (Family StateFamily)
open RwLog.Optimized.TreeAutomata (Automaton)
open TreePair (ExpressionAt ReportAt modelMode modelOperation language OwnedMachine ownedView owned_view_spec)
open TreeAutomataNative (Machine Valid model)

structure Layout (a b : Machine) : Prop where
  symbols : a.symbols.val = b.symbols.val
  default : a.default = b.default
  applications : a.application.val = b.application.val
  count : a.accepting.val.length = b.accepting.val.length

private theorem Layout.symbol (nm : Option Nat → Sym) (hnm : Function.Injective nm)
    {a b : Machine} (layout : Layout a b) (ha : Valid a) (hb : Valid b) (symbol : Sym) :
    ((model nm a ha).symbol symbol).val = ((model nm b hb).symbol symbol).val := by
  have tracked : (model nm a ha).tracked = (model nm b hb).tracked := by
    change (a.symbols.val.map _).toFinset = (b.symbols.val.map _).toFinset
    rw [layout.symbols]
  by_cases h : symbol ∈ (model nm a ha).tracked
  · change symbol ∈ (a.symbols.val.map _).toFinset at h
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    rw [TreeAutomataNative.nameOf, ← TreeAutomataNative.symbol_model hnm a ha,
      ← TreeAutomataNative.symbol_model hnm b hb, layout.symbols, layout.default]
  · have h' : symbol ∉ (model nm b hb).tracked := by rw [← tracked]; exact h
    rw [(model nm a ha).symbol_untracked h, (model nm b hb).symbol_untracked h']
    change a.default.val = b.default.val
    rw [layout.default]

private theorem Layout.run (nm : Option Nat → Sym) (hnm : Function.Injective nm)
    {a b : Machine} (layout : Layout a b) (ha : Valid a) (hb : Valid b) (term : GTerm) :
    ((model nm a ha).run term).val = ((model nm b hb).run term).val := by
  induction term with
  | var impossible => exact nomatch impossible
  | sym symbol => exact layout.symbol nm hnm ha hb symbol
  | app left right ihl ihr =>
    have hindex : ((model nm a ha).run left).val * a.accepting.val.length + ((model nm a ha).run right).val =
      ((model nm b hb).run left).val * b.accepting.val.length + ((model nm b hb).run right).val := by
      rw [ihl, ihr, layout.count]
    let ai := ((model nm a ha).run left).val * a.accepting.val.length + ((model nm a ha).run right).val
    let bi := ((model nm b hb).run left).val * b.accepting.val.length + ((model nm b hb).run right).val
    have hai : ai < a.application.val.length := TreeAutomataNative.application_index_lt a ha _ _
    have hbi : bi < b.application.val.length := TreeAutomataNative.application_index_lt b hb _ _
    have hs : a.application.val[ai]? = b.application.val[bi]? := by
      rw [layout.applications, show ai = bi from hindex]
    rw [List.getElem?_eq_getElem hai, List.getElem?_eq_getElem hbi] at hs
    exact congrArg UScalar.val (Option.some.inj hs)

private def transitionRun (nm : Option Nat → Sym) (carrier : Machine) (hc : Valid carrier) (term : GTerm) : Nat :=
  ((model nm carrier hc).run term).val

private def mask (machine : Machine) : Set Nat := {state | machine.accepting.val[state]? = some true}

private theorem Layout.language (nm : Option Nat → Sym) (hnm : Function.Injective nm)
    {machine carrier : Machine} (layout : Layout machine carrier) (hm : Valid machine) (hc : Valid carrier) :
    language nm machine hm = transitionRun nm carrier hc ⁻¹' mask machine := by
  ext term
  change machine.accepting.val[((model nm machine hm).run term).val] = true ↔
    machine.accepting.val[transitionRun nm carrier hc term]? = some true
  rw [transitionRun, ← layout.run nm hnm hm hc term, List.getElem?_eq_getElem ((model nm machine hm).run term).isLt]
  simp

inductive Aligned (carrier : Machine) : tree_pair.Expr → StateFamily → Prop where
  | empty : Aligned carrier .Empty .empty
  | leaf {mode : tree_pair.Mode} {left right : OwnedMachine} :
      Layout (ownedView left) carrier → Layout (ownedView right) carrier →
      Aligned carrier (.Leaf mode left right) (.leaf (modelMode mode) (mask (ownedView left)) (mask (ownedView right)))
  | gate {op left right a b} : Aligned carrier left a → Aligned carrier right b →
      Aligned carrier (.Gate op left right) (.gate (modelOperation op) a b)

private theorem Aligned.inflate (nm : Option Nat → Sym) (hnm : Function.Injective nm)
    {carrier : Machine} (hc : Valid carrier) {expression : tree_pair.Expr} {states : StateFamily}
    (aligned : Aligned carrier expression states) {family : Family} (he : ExpressionAt nm expression family) :
    family = states.inflate (transitionRun nm carrier hc) := by
  induction aligned generalizing family with
  | empty => cases he; rfl
  | leaf hl hr =>
    cases he with
    | leaf hvl hvr =>
      simp only [StateFamily.inflate, ← hl.language nm hnm hvl hc, ← hr.language nm hnm hvr hc]
  | gate _ _ ihl ihr =>
    cases he with
    | gate hl hr => simp only [StateFamily.inflate, ihl hl, ihr hr]

private def Verdict (P : Prop) : Option Bool → Prop
  | none => True
  | some yes => yes = true ↔ P

private def Within (P : Prop) (work : Usize) (out : Option Bool × Usize) : Prop :=
  out.2.val ≤ work.val ∧ Verdict P out.1

private theorem Verdict.congr {P Q : Prop} {result : Option Bool}
    (h : Verdict P result) (eq : P ↔ Q) : Verdict Q result := by
  cases result with
  | none => trivial
  | some yes => exact h.trans eq

private theorem Within.congr {P Q : Prop} {work : Usize} {out : Option Bool × Usize}
    (h : Within P work out) (eq : P ↔ Q) : Within Q work out :=
  ⟨h.1, h.2.congr eq⟩

private theorem Within.weaken {P : Prop} {before now : Usize} {out : Option Bool × Usize}
    (h : Within P now out) (hle : now.val ≤ before.val) : Within P before out :=
  ⟨h.1.trans hle, h.2⟩

private theorem prefix_step {α : Type} {a b : List α} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) (hp : a.take i = b.take i)
    (he : a[i] = b[i]) : a.take (i + 1) = b.take (i + 1) := by
  rw [List.take_succ_eq_append_getElem ha, List.take_succ_eq_append_getElem hb, hp, he]

private theorem nth_eq {α : Type} {a b : List α} {i : Nat}
    (ha : i < a.length) (hb : i < b.length) (he : a = b) : a[i] = b[i] := by
  cases he
  rfl

private theorem spent (work : Usize) (h : work ≠ 0#usize) : 1 ≤ work.val := by scalar_tac

private theorem compare_applications_spec (a b : Slice Usize) (work : Usize)
    (hlen : a.val.length = b.val.length) :
    tree_pair.empty.compare_applications a b work ⦃ Within (a.val = b.val) work ⦄ := by
  unfold tree_pair.empty.compare_applications tree_pair.empty.compare_applications_loop
  apply loop.spec_decr_nat
    (fun cfg : Usize × Usize => a.val.length - cfg.2.val)
    (fun cfg => cfg.1.val ≤ work.val ∧ cfg.2.val ≤ a.val.length ∧
      a.val.take cfg.2.val = b.val.take cfg.2.val)
  · rintro ⟨now, index⟩ ⟨hnow, hindex, hprefix⟩
    unfold tree_pair.empty.compare_applications_loop.body
    dsimp only at hnow hindex hprefix ⊢
    split
    · have ha : index.val < a.val.length := by scalar_tac
      have hb : index.val < b.val.length := hlen ▸ ha
      split
      · exact (WP.spec_ok _).mpr ⟨hnow, trivial⟩
      · rename_i hnonzero
        step with Usize.sub_spec (x := now) (y := 1#usize) (spent now hnonzero) as ⟨nextWork, hw⟩
        have hle : nextWork.val ≤ work.val := by omega
        step with Slice.index_usize_spec a index ha as ⟨left, hl⟩
        step with Slice.index_usize_spec b index hb as ⟨right, hr⟩
        split
        · rename_i hne
          have hne' : left ≠ right := by simpa using hne
          exact (WP.spec_ok _).mpr ⟨hle, by simpa [Verdict] using (fun he : a.val = b.val =>
            hne' (hl.trans ((nth_eq ha hb he).trans hr.symm)))⟩
        · rename_i he
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          refine ⟨hle, by omega, ?_, by omega⟩
          rw [hn]
          have he' : left = right := UScalar.eq_of_val_eq (by simpa using he)
          exact prefix_step ha hb hprefix (hl.symm.trans (he'.trans hr))
    · have he : index.val = a.val.length := by scalar_tac
      have hb : index.val = b.val.length := he.trans hlen
      have heq : a.val = b.val := by
        rwa [show a.val.take index.val = a.val by rw [he, List.take_length],
          show b.val.take index.val = b.val by rw [hb, List.take_length]] at hprefix
      exact (WP.spec_ok _).mpr ⟨hnow, by simp [Verdict, heq]⟩
  · exact ⟨le_rfl, by simp, by simp⟩

private theorem symbol_matches_spec (a b : tree_automata.SymbolRow) :
    tree_pair.empty.symbol_matches a b ⦃ result => result = true ↔ a = b ⦄ := by
  unfold tree_pair.empty.symbol_matches
  split
  · rename_i hsym
    apply (WP.spec_ok _).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hdest
      cases a; cases b
      simp_all
    · exact congrArg tree_automata.SymbolRow.destination
  · rename_i hne
    apply (WP.spec_ok _).mpr
    simp only [Bool.false_eq_true, false_iff]
    rintro rfl
    exact hne rfl

private theorem compare_symbols_spec (a b : Slice tree_automata.SymbolRow) (work : Usize)
    (hlen : a.val.length = b.val.length) :
    tree_pair.empty.compare_symbols a b work ⦃ Within (a.val = b.val) work ⦄ := by
  unfold tree_pair.empty.compare_symbols tree_pair.empty.compare_symbols_loop
  apply loop.spec_decr_nat
    (fun cfg : Usize × Usize => a.val.length - cfg.2.val)
    (fun cfg => cfg.1.val ≤ work.val ∧ cfg.2.val ≤ a.val.length ∧
      a.val.take cfg.2.val = b.val.take cfg.2.val)
  · rintro ⟨now, index⟩ ⟨hnow, hindex, hprefix⟩
    unfold tree_pair.empty.compare_symbols_loop.body
    dsimp only at hnow hindex hprefix ⊢
    split
    · have ha : index.val < a.val.length := by scalar_tac
      have hb : index.val < b.val.length := hlen ▸ ha
      split
      · exact (WP.spec_ok _).mpr ⟨hnow, trivial⟩
      · rename_i hnonzero
        step with Usize.sub_spec (x := now) (y := 1#usize) (spent now hnonzero) as ⟨nextWork, hw⟩
        have hle : nextWork.val ≤ work.val := by omega
        step with Slice.index_usize_spec a index ha as ⟨left, hl⟩
        step with Slice.index_usize_spec b index hb as ⟨right, hr⟩
        step with symbol_matches_spec left right as ⟨same, hs⟩
        split
        · rename_i he
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          refine ⟨hle, by omega, ?_, by omega⟩
          rw [hn]
          exact prefix_step ha hb hprefix (hl.symm.trans ((hs.mp he).trans hr))
        · rename_i hne
          exact (WP.spec_ok _).mpr ⟨hle, by simpa [Verdict] using (fun he : a.val = b.val =>
            hne (hs.mpr (hl.trans ((nth_eq ha hb he).trans hr.symm))))⟩
    · have he : index.val = a.val.length := by scalar_tac
      have hb : index.val = b.val.length := he.trans hlen
      have heq : a.val = b.val := by
        rwa [show a.val.take index.val = a.val by rw [he, List.take_length],
          show b.val.take index.val = b.val by rw [hb, List.take_length]] at hprefix
      exact (WP.spec_ok _).mpr ⟨hnow, by simp [Verdict, heq]⟩
  · exact ⟨le_rfl, by simp, by simp⟩

private theorem parts_spec (machine : Machine) :
    tree_automata.parts machine ⦃ out =>
      out = (machine.symbols, machine.default, machine.application, machine.accepting) ⦄ :=
  (WP.spec_ok _).mpr rfl

private theorem same_layout_spec (a b : Machine) (work : Usize) :
    tree_pair.empty.same_layout a b work ⦃ Within (Layout a b) work ⦄ := by
  unfold tree_pair.empty.same_layout
  split
  · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
  · rename_i hnonzero
    step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
    have hnle : next.val ≤ work.val := by omega
    step with parts_spec a as ⟨asym, adefault, aapp, aaccept, haParts⟩
    step with parts_spec b as ⟨bsym, bdefault, bapp, baccept, hbParts⟩
    subst asym adefault aapp aaccept bsym bdefault bapp baccept
    split
    · rename_i hne
      have hne' : a.default ≠ b.default := by simpa using hne
      exact (WP.spec_ok _).mpr ⟨hnle, by simpa [Verdict] using (fun h : Layout a b => hne' h.default)⟩
    · rename_i hd
      have hdefault : a.default = b.default := UScalar.eq_of_val_eq (by simpa using hd)
      split
      · have hne : a.accepting.val.length ≠ b.accepting.val.length := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨hnle, by simpa [Verdict] using fun h : Layout a b => hne h.count⟩
      · have hc : a.accepting.val.length = b.accepting.val.length := by scalar_tac
        split
        · have hne : a.symbols.val.length ≠ b.symbols.val.length := by scalar_tac
          exact (WP.spec_ok _).mpr ⟨hnle, by simpa [Verdict] using (fun h : Layout a b =>
            hne (congrArg List.length h.symbols))⟩
        · have hs : a.symbols.val.length = b.symbols.val.length := by scalar_tac
          split
          · have hne : a.application.val.length ≠ b.application.val.length := by scalar_tac
            exact (WP.spec_ok _).mpr ⟨hnle, by simpa [Verdict] using (fun h : Layout a b =>
              hne (congrArg List.length h.applications))⟩
          · have ha : a.application.val.length = b.application.val.length := by scalar_tac
            step with compare_symbols_spec a.symbols b.symbols next hs as ⟨yes, rem, hes⟩
            change rem.val ≤ next.val ∧ Verdict _ yes at hes
            cases yes with
            | none => exact (WP.spec_ok _).mpr ⟨hes.1.trans hnle, trivial⟩
            | some yes =>
              dsimp only
              split
              · rename_i hy
                have hsym : a.symbols.val = b.symbols.val := hes.2.mp hy
                step with compare_applications_spec a.application b.application rem ha as ⟨out, hr⟩
                exact (hr.congr ⟨fun happ => ⟨hsym, hdefault, happ, hc⟩, Layout.applications⟩).weaken
                  (hes.1.trans hnle)
              · rename_i hy
                exact (WP.spec_ok _).mpr ⟨hes.1.trans hnle, hes.2.trans
                  ⟨fun h => (hy (hes.2.mpr h)).elim, fun l => l.symbols⟩⟩

private theorem check_leaf_spec (a b carrier : Machine) (work : Usize) :
    tree_pair.empty.check_leaf a b carrier work ⦃ Within (Layout a carrier ∧ Layout b carrier) work ⦄ := by
  unfold tree_pair.empty.check_leaf
  step with same_layout_spec a carrier work as ⟨left, rem, hl⟩
  change rem.val ≤ work.val ∧ Verdict _ left at hl
  cases left with
  | none => exact (WP.spec_ok _).mpr ⟨hl.1, trivial⟩
  | some yes =>
    dsimp only
    split
    · rename_i hy
      have ha : Layout a carrier := hl.2.mp hy
      step with same_layout_spec b carrier rem as ⟨right, hr⟩
      exact (hr.congr ⟨fun h => ⟨ha, h⟩, And.right⟩).weaken hl.1
    · rename_i hy
      exact (WP.spec_ok _).mpr ⟨hl.1, hl.2.trans
        ⟨fun h => (hy (hl.2.mpr h)).elim, And.left⟩⟩

private theorem exists_leaf (carrier : Machine) (left right : OwnedMachine) (mode : tree_pair.Mode) :
    (Layout (ownedView left) carrier ∧ Layout (ownedView right) carrier) ↔
      ∃ states, Aligned carrier (.Leaf mode left right) states := by
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨_, .leaf hl hr⟩
  · rintro ⟨_, h⟩
    cases h with
    | leaf hl hr => exact ⟨hl, hr⟩

private theorem exists_gate (carrier : Machine) (op : tree_pair.Operation) (left right : tree_pair.Expr) :
    ((∃ a, Aligned carrier left a) ∧ (∃ b, Aligned carrier right b)) ↔
      ∃ out, Aligned carrier (.Gate op left right) out := by
  constructor
  · rintro ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
    exact ⟨_, .gate hl hr⟩
  · rintro ⟨_, h⟩
    cases h with
    | gate hl hr => exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩

private theorem check_layout_spec (expression : tree_pair.Expr) (carrier : Machine) (work : Usize) :
    tree_pair.empty.check_layout expression carrier work ⦃
      Within (∃ states, Aligned carrier expression states) work ⦄ := by
  induction expression generalizing work with
  | Empty =>
    rw [tree_pair.empty.check_layout]
    split
    · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
    · rename_i hnonzero
      step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
      exact ⟨by change next.val ≤ work.val; omega, by simp [Verdict, show ∃ states, Aligned carrier .Empty states from ⟨_, .empty⟩]⟩
  | Leaf mode left right =>
    rw [tree_pair.empty.check_layout]
    split
    · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
    · rename_i hnonzero
      step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
      step with owned_view_spec left as ⟨lv, hlv⟩
      step with owned_view_spec right as ⟨rv, hrv⟩
      subst lv rv
      step with check_leaf_spec (ownedView left) (ownedView right) carrier next as ⟨out, hr⟩
      exact (hr.congr (exists_leaf carrier left right mode)).weaken (by omega)
  | Gate op left right ihl ihr =>
    rw [tree_pair.empty.check_layout]
    split
    · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
    · rename_i hnonzero
      step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
      have hnext : next.val ≤ work.val := by omega
      step with ihl next as ⟨accepted, rem, hl⟩
      change rem.val ≤ next.val ∧ Verdict _ accepted at hl
      cases accepted with
      | none => exact (WP.spec_ok _).mpr ⟨hl.1.trans hnext, trivial⟩
      | some yes =>
        dsimp only
        split
        · rename_i hy
          have hal : ∃ a, Aligned carrier left a := hl.2.mp hy
          step with ihr rem as ⟨out, hr⟩
          exact (hr.congr ((show _ ↔ _ from ⟨fun p => ⟨hal, p⟩, And.right⟩).trans
            (exists_gate carrier op left right))).weaken (hl.1.trans hnext)
        · rename_i hy
          exact (WP.spec_ok _).mpr ⟨hl.1.trans hnext, hl.2.trans
            (((show _ ↔ _ from ⟨fun h => (hy (hl.2.mpr h)).elim, And.left⟩)).trans
              (exists_gate carrier op left right))⟩

private theorem accepting_spec (machine : Machine) (state : Usize)
    (hb : state.val < machine.accepting.val.length) :
    tree_pair.empty.accepting machine state ⦃ b => b = true ↔ state.val ∈ mask machine ⦄ := by
  unfold tree_pair.empty.accepting
  step with parts_spec machine as ⟨symbols, default, applications, accepting, hp⟩
  subst symbols default applications accepting
  step with Slice.index_usize_spec machine.accepting state hb as ⟨value, hv⟩
  rw [hv]
  simp [mask, List.getElem?_eq_getElem hb]

private def Link (mode : tree_pair.Mode) (left right : Usize) : Prop :=
  match mode with
  | .Independent => True
  | .Linked => left.val = right.val

private theorem allows_spec (mode : tree_pair.Mode) (left right : Usize) :
    tree_pair.allows mode (left = right) ⦃ yes => yes = true ↔ Link mode left right ⦄ := by
  cases mode
  · exact (WP.spec_ok _).mpr (by simp [Link])
  · exact (WP.spec_ok _).mpr (by simpa [Link] using
      (show left = right ↔ left.val = right.val from ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩))

private def Ends (op : tree_pair.Operation) (accepted : Bool) : Prop :=
  match op with
  | .Union => accepted = true
  | .Intersection => accepted = false

private theorem decided_spec (op : tree_pair.Operation) (accepted : Bool) :
    tree_pair.decided op accepted ⦃ yes => yes = true ↔ Ends op accepted ⦄ := by
  cases op <;> exact (WP.spec_ok _).mpr (by simp [Ends])

private theorem stop_gate (op : tree_pair.Operation) (a b : StateFamily)
    (left right : Nat) (accepted : Bool)
    (hleft : accepted = true ↔ a.holds left right (left = right)) (hend : Ends op accepted) :
    accepted = true ↔ (StateFamily.gate (modelOperation op) a b).holds left right (left = right) := by
  cases op
  · change accepted = true at hend
    simp only [modelOperation, StateFamily.holds]
    exact ⟨fun h => .inl (hleft.mp h), fun _ => hend⟩
  · change accepted = false at hend
    simp only [modelOperation, StateFamily.holds, ← hleft, hend, Bool.false_eq_true, false_and]

private theorem continue_gate (op : tree_pair.Operation) (a b : StateFamily)
    (left right : Nat) (accepted : Bool)
    (hleft : accepted = true ↔ a.holds left right (left = right)) (hmore : ¬ Ends op accepted) :
    b.holds left right (left = right) ↔
      (StateFamily.gate (modelOperation op) a b).holds left right (left = right) := by
  cases op
  · change ¬ accepted = true at hmore
    simp [modelOperation, StateFamily.holds, ← hleft, hmore]
  · have hyes : accepted = true := by cases accepted <;> simp_all [Ends]
    simp [modelOperation, StateFamily.holds, ← hleft, hyes]

private theorem evaluate_states_spec {carrier : Machine} {expression : tree_pair.Expr} {family : StateFamily}
    (aligned : Aligned carrier expression family) (left right work : Usize)
    (hl : left.val < carrier.accepting.val.length) (hr : right.val < carrier.accepting.val.length) :
    tree_pair.empty.evaluate_states expression left right work ⦃
      Within (family.holds left.val right.val (left.val = right.val)) work ⦄ := by
  induction aligned generalizing work with
  | empty =>
    rw [tree_pair.empty.evaluate_states]
    split
    · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
    · rename_i hnonzero
      step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
      exact ⟨by change next.val ≤ work.val; omega, by simp [Verdict, StateFamily.holds]⟩
  | leaf leftLayout rightLayout =>
    rename_i mode leftTable rightTable
    let lmachine := ownedView leftTable
    let rmachine := ownedView rightTable
    rw [tree_pair.empty.evaluate_states]
    split
    · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
    · rename_i hnonzero
      step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
      have hnle : next.val ≤ work.val := by omega
      have hleft : left.val < lmachine.accepting.val.length := leftLayout.count.symm ▸ hl
      have hright : right.val < rmachine.accepting.val.length := rightLayout.count.symm ▸ hr
      have normal : (StateFamily.leaf (modelMode mode) (mask lmachine) (mask rmachine)).holds
          left.val right.val (left.val = right.val) ↔
          left.val ∈ mask lmachine ∧ right.val ∈ mask rmachine ∧ Link mode left right := by
        cases mode <;> rfl
      step with allows_spec mode left right as ⟨allowed, ha⟩
      split
      · rename_i hy
        have hal : Link mode left right := ha.mp hy
        step with owned_view_spec leftTable as ⟨lv, hlv⟩
        subst lv
        step with accepting_spec lmachine left hleft as ⟨yesLeft, helm⟩
        split
        · rename_i hm
          have hml : left.val ∈ mask lmachine := helm.mp hm
          step with owned_view_spec rightTable as ⟨rv, hrv⟩
          subst rv
          step with accepting_spec rmachine right hright as ⟨yesRight, herm⟩
          exact ⟨hnle, herm.trans ⟨fun p => normal.mpr ⟨hml, p, hal⟩, fun p => (normal.mp p).2.1⟩⟩
        · rename_i hm
          exact (WP.spec_ok _).mpr ⟨hnle, by simpa [Verdict] using fun p => hm (helm.mpr (normal.mp p).1)⟩
      · rename_i hy
        exact (WP.spec_ok _).mpr ⟨hnle, by simpa [Verdict] using fun p => hy (ha.mpr (normal.mp p).2.2)⟩
  | gate hlft hrgt ihl ihr =>
    rename_i op lexp rexp a b
    rw [tree_pair.empty.evaluate_states]
    split
    · exact (WP.spec_ok _).mpr ⟨le_rfl, trivial⟩
    · rename_i hnonzero
      step with Usize.sub_spec (x := work) (y := 1#usize) (spent work hnonzero) as ⟨next, hn⟩
      have hnle : next.val ≤ work.val := by omega
      step with ihl next as ⟨out, rem, hleft⟩
      change rem.val ≤ next.val ∧ Verdict _ out at hleft
      cases out with
      | none => exact (WP.spec_ok _).mpr ⟨hleft.1.trans hnle, trivial⟩
      | some accepted =>
        dsimp only
        step with decided_spec op accepted as ⟨stop, hs⟩
        split
        · rename_i hstop
          exact (WP.spec_ok _).mpr ⟨hleft.1.trans hnle,
            stop_gate op a b left.val right.val accepted hleft.2 (hs.mp hstop)⟩
        · rename_i hcontinue
          step with ihr rem as ⟨answer, hout⟩
          exact (hout.congr (continue_gate op a b left.val right.val accepted hleft.2
            (fun h => hcontinue (hs.mpr h)))).weaken (hleft.1.trans hnle)

private theorem scan_hit {α : Type} {xs : List α} {i : Nat} {P : α → Prop}
    (hi : i < xs.length) (hit : P xs[i]) : ∃ x ∈ xs.drop i, P x := by
  rw [List.drop_eq_getElem_cons hi]
  exact ⟨_, List.mem_cons_self, hit⟩

private theorem scan_skip {α : Type} {xs : List α} {i : Nat} {P : α → Prop}
    (hi : i < xs.length) (miss : ¬ P xs[i]) :
    (∃ x ∈ xs.drop (i + 1), P x) ↔ ∃ x ∈ xs.drop i, P x := by
  conv_rhs => rw [List.drop_eq_getElem_cons hi]
  constructor
  · rintro ⟨x, hm, hp⟩
    exact ⟨x, List.mem_cons_of_mem _ hm, hp⟩
  · rintro ⟨x, hm, hp⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (miss hp).elim
    · exact ⟨x, hm, hp⟩

private theorem any_right_spec {carrier : Machine} {expression : tree_pair.Expr} {family : StateFamily}
    (aligned : Aligned carrier expression family) (left : Usize) (states : Slice Usize)
    (work index : Usize) (hl : left.val < carrier.accepting.val.length)
    (hb : ∀ state ∈ states.val, state.val < carrier.accepting.val.length) :
    tree_pair.empty.any_right expression left states work index ⦃ Within
      (∃ right ∈ states.val.drop index.val, family.holds left.val right.val (left.val = right.val)) work ⦄ := by
  obtain ⟨gap, hgap⟩ : ∃ gap, gap = states.val.length - index.val := ⟨_, rfl⟩
  induction gap using Nat.strong_induction_on generalizing work index with
  | h gap ih =>
    rw [tree_pair.empty.any_right]
    split
    · have hi : states.val.length ≤ index.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨le_rfl, by simp [Verdict, List.drop_eq_nil_of_le hi]⟩
    · have hi : index.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states index hi as ⟨right, hr⟩
      have hright : right.val < carrier.accepting.val.length := hb right (hr.symm ▸ List.getElem_mem hi)
      step with evaluate_states_spec aligned left right work hl hright as ⟨result, rem, he⟩
      change rem.val ≤ work.val ∧ Verdict _ result at he
      cases result with
      | none => exact (WP.spec_ok _).mpr ⟨he.1, trivial⟩
      | some yes =>
        dsimp only
        split
        · rename_i hy
          have hh := hr ▸ (he.2.mp hy)
          exact (WP.spec_ok _).mpr ⟨he.1, ⟨fun _ => scan_hit hi hh, fun _ => hy⟩⟩
        · rename_i hy
          have miss : ¬ family.holds left.val states.val[index.val].val (left.val = states.val[index.val].val) :=
            hr ▸ (fun h => hy (he.2.mpr h))
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have hs := scan_skip (P := fun r : Usize => family.holds left.val r.val (left.val = r.val)) hi miss
          rw [← hn] at hs
          have hsmaller : states.val.length - next.val < gap := by omega
          step with ih _ hsmaller rem next rfl as ⟨answer, hout⟩
          exact (hout.congr hs).weaken he.1

private theorem any_pair_spec {carrier : Machine} {expression : tree_pair.Expr} {family : StateFamily}
    (aligned : Aligned carrier expression family) (states : Slice Usize) (work index : Usize)
    (hb : ∀ state ∈ states.val, state.val < carrier.accepting.val.length) :
    tree_pair.empty.any_pair expression states work index ⦃ Within
      (∃ left ∈ states.val.drop index.val, ∃ right ∈ states.val,
        family.holds left.val right.val (left.val = right.val)) work ⦄ := by
  obtain ⟨gap, hgap⟩ : ∃ gap, gap = states.val.length - index.val := ⟨_, rfl⟩
  induction gap using Nat.strong_induction_on generalizing work index with
  | h gap ih =>
    rw [tree_pair.empty.any_pair]
    split
    · have hi : states.val.length ≤ index.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨le_rfl, by simp [Verdict, List.drop_eq_nil_of_le hi]⟩
    · have hi : index.val < states.val.length := by scalar_tac
      step with Slice.index_usize_spec states index hi as ⟨left, hl⟩
      have hleft : left.val < carrier.accepting.val.length := hb left (hl.symm ▸ List.getElem_mem hi)
      step with any_right_spec aligned left states work 0#usize hleft hb as ⟨result, rem, he⟩
      change rem.val ≤ work.val ∧ Verdict _ result at he
      cases result with
      | none => exact (WP.spec_ok _).mpr ⟨he.1, trivial⟩
      | some yes =>
        dsimp only
        have hv : yes = true ↔ ∃ right ∈ states.val, family.holds left.val right.val (left.val = right.val) := by
          simpa [Verdict] using he.2
        split
        · rename_i hy
          have hh := hl ▸ (hv.mp hy)
          exact (WP.spec_ok _).mpr ⟨he.1, ⟨fun _ => scan_hit hi hh, fun _ => hy⟩⟩
        · rename_i hy
          have miss : ¬ ∃ right ∈ states.val, family.holds states.val[index.val].val right.val
              (states.val[index.val].val = right.val) := hl ▸ (fun h => hy (hv.mpr h))
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have hs := scan_skip (P := fun l : Usize => ∃ r ∈ states.val,
            family.holds l.val r.val (l.val = r.val)) hi miss
          rw [← hn] at hs
          have hsmaller : states.val.length - next.val < gap := by omega
          step with ih _ hsmaller rem next rfl as ⟨answer, hout⟩
          exact (hout.congr hs).weaken he.1

private theorem reached_range (nm : Option Nat → Sym) (carrier : Machine) (hc : Valid carrier)
    (states : List Usize) (reached : TreeAutomataNative.ReachableContents nm carrier hc states) (code : Nat) :
    code ∈ Set.range (transitionRun nm carrier hc) ↔ ∃ state ∈ states, state.val = code := by
  constructor
  · rintro ⟨term, rfl⟩
    exact (reached.exact ((model nm carrier hc).run term)).mpr
      ((Automaton.mem_reachable _ _).mpr ⟨term, rfl⟩)
  · rintro ⟨state, hm, rfl⟩
    obtain ⟨term, ht⟩ := reached.known.2 state hm
    exact ⟨term, ht.symm⟩

private theorem nonempty_on_reached (nm : Option Nat → Sym) (carrier : Machine) (hc : Valid carrier)
    (states : List Usize) (reached : TreeAutomataNative.ReachableContents nm carrier hc states)
    (family : StateFamily) :
    (family.inflate (transitionRun nm carrier hc)).den.Nonempty ↔
      ∃ left ∈ states, ∃ right ∈ states, family.holds left.val right.val (left.val = right.val) := by
  rw [StateFamily.nonempty_iff]
  constructor
  · rintro ⟨left, hl, right, hr, hf⟩
    obtain ⟨l, hml, hel⟩ := (reached_range nm carrier hc states reached left).mp hl
    obtain ⟨r, hmr, her⟩ := (reached_range nm carrier hc states reached right).mp hr
    exact ⟨l, hml, r, hmr, by simpa [hel, her] using hf⟩
  · rintro ⟨l, hl, r, hr, hf⟩
    exact ⟨l.val, (reached_range nm carrier hc states reached _).mpr ⟨l, hl, rfl⟩,
      r.val, (reached_range nm carrier hc states reached _).mpr ⟨r, hr, rfl⟩, hf⟩

/-- The exact result concerns ground source tree pairs. Reachability charges one
ordered transition per reached-state pair. The independently bounded report
work covers layout checking and evaluated circuit nodes. -/
def EmptinessAt (nm : Option Nat → Sym) (report : tree_pair.Report) (family : Family)
    (carrier : Machine) (hc : Valid carrier) (seeds transitions work : Nat) : tree_pair.empty.Emptiness → Prop
  | .Exact empty reached pairs remaining => (empty = true ↔ ¬ family.den.Nonempty) ∧
      reached.val = (model nm carrier hc).reachable.card ∧ reached.val ≤ 64 ∧
      pairs.val = reached.val ^ 2 ∧ pairs.val ≤ transitions ∧ remaining.val ≤ work ∧
      carrier.symbols.val.length < seeds
  | .DifferentLayout => ¬ ∃ projected, Aligned carrier report.expression projected
  | .SeedLimit => seeds ≤ carrier.symbols.val.length
  | .TransitionLimit => carrier.symbols.val.length < seeds
  | .FrontierLimit => 64 < (model nm carrier hc).reachable.card
  | .WorkLimit => True

theorem is_empty_on_spec (nm : Option Nat → Sym) (hnm : Function.Injective nm)
    (report : tree_pair.Report) (family : Family) (hreport : ReportAt nm report family)
    (carrier : Machine) (hc : Valid carrier) (seeds transitions work : Usize) :
    tree_pair.empty.Report.is_empty_on report carrier seeds transitions work ⦃
      EmptinessAt nm report family carrier hc seeds.val transitions.val work.val ⦄ := by
  unfold tree_pair.empty.Report.is_empty_on
  step with check_layout_spec report.expression carrier work as ⟨found, rem, hl⟩
  change rem.val ≤ work.val ∧ Verdict _ found at hl
  cases found with
  | none => exact (WP.spec_ok _).mpr trivial
  | some found =>
    dsimp only
    split
    · rename_i hy
      obtain ⟨projected, ha⟩ := hl.2.mp hy
      have hinflate := ha.inflate nm hnm hc hreport.expression
      step with TreeAutomataNative.reachable_states_spec hnm carrier hc seeds transitions as ⟨result, hr⟩
      cases result with
      | SeedLimit => exact (WP.spec_ok _).mpr hr
      | PairLimit => exact (WP.spec_ok _).mpr hr
      | Exact states pairs =>
        dsimp only
        obtain ⟨hstates, hseed, hpairs, hbudget⟩ := hr
        split
        · have hb : 64 < states.val.length := by scalar_tac
          exact (WP.spec_ok _).mpr (by simpa only [EmptinessAt, ← hstates.count] using hb)
        · have hcap : states.val.length ≤ 64 := by scalar_tac
          have hslice : states.deref.val = states.val := by simp [alloc.vec.Vec.deref]
          have hbounds : ∀ state ∈ states.deref.val, state.val < carrier.accepting.val.length := by
            rw [hslice]
            exact fun _ h => hstates.known.bound h
          step with any_pair_spec ha states.deref rem 0#usize hbounds as ⟨answer, rest, hresult⟩
          change rest.val ≤ rem.val ∧ Verdict _ answer at hresult
          cases answer with
          | none => exact (WP.spec_ok _).mpr trivial
          | some yes =>
            dsimp only
            have hexact : yes = true ↔ family.den.Nonempty := by
              rw [hinflate, nonempty_on_reached nm carrier hc states.val hstates projected]
              simpa [hslice, Verdict] using hresult.2
            refine (WP.spec_ok _).mpr ⟨?_, hstates.count, hcap, hpairs, hbudget, hresult.1.trans hl.1, hseed⟩
            cases yes <;> simp_all
    · rename_i hno
      exact (WP.spec_ok _).mpr (fun h => hno (hl.2.mpr h))

end RwLogVerified.TreePairEmpty
