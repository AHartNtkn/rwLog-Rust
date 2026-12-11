import RwLogVerified.TreeAutomataNative
import RwLog.Optimized.TreePair

/-! # Exact bounded circuits over native ranked tree automata -/

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog RwLog.Optimized alloc.vec

namespace RwLogVerified.TreePair

open FinitePlan (GroundAt groundPattern_injective)
open RootBoundary (UnchangedWithin)
open WordPlan (Reads)
open Optimized.TreePair (Family)

abbrev Machine := tree_automata.Machine

abbrev OwnedMachine := tree_automata.OwnedMachine

def ownedView (table : OwnedMachine) : Machine :=
  ⟨table.symbols.deref, table.default, table.application.deref, table.accepting.deref⟩

theorem owned_view_spec (table : OwnedMachine) :
    tree_automata.OwnedMachine.view table ⦃ machine => machine = ownedView table ⦄ :=
  (WP.spec_ok _).mpr rfl

private theorem snapshot_symbols_spec (symbols : Slice tree_automata.SymbolRow) :
    tree_automata.snapshot_symbols symbols ⦃ copied => copied.val = symbols.val ⦄ := by
  unfold tree_automata.snapshot_symbols tree_automata.snapshot_symbols_loop
  apply loop.spec_decr_nat
    (fun state : Vec tree_automata.SymbolRow × Usize => symbols.val.length - state.2.val)
    (fun state => state.2.val ≤ symbols.val.length ∧ state.1.val = symbols.val.take state.2.val)
  · rintro ⟨copied, index⟩ ⟨hlen, heq⟩
    unfold tree_automata.snapshot_symbols_loop.body
    dsimp only at hlen heq ⊢
    split
    · have hi : index.val < symbols.val.length := by scalar_tac
      have hroom : copied.val.length < Usize.max := by
        rw [heq, List.length_take_of_le hlen]
        exact hi.trans_le symbols.length_ineq
      step with Slice.index_usize_spec symbols index hi as ⟨row, hrow⟩
      step with Vec.push_spec copied row hroom as ⟨next, hn⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨after, ha⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ha, List.take_succ_eq_append_getElem hi, ← hrow, ← heq, hn]
    · have hs : index.val = symbols.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [hs, List.take_length] using heq)
  · simp [Vec.new]

private theorem snapshot_spec (machine : Machine) :
    tree_automata.OwnedMachine.snapshot machine ⦃ table => ownedView table = machine ⦄ := by
  unfold tree_automata.OwnedMachine.snapshot
  step with snapshot_symbols_spec machine.symbols as ⟨symbols, hsymbols⟩
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneUsize machine.application
    (by intro _ _; rfl) as ⟨applications, happlications⟩
  step with alloc.slice.Slice.to_vec_spec core.clone.CloneBool machine.accepting
    (by intro _ _; rfl) as ⟨accepting, haccepting⟩
  have hrows : symbols.deref = machine.symbols := Slice.ext _ _ (by
    simpa only [Vec.deref, Slice.from_val] using hsymbols)
  have happ : applications.deref = machine.application := Slice.ext _ _ (by
    simpa only [Vec.deref, Slice.from_val, Vec.val] using congrArg Slice.val happlications.symm)
  have hacc : accepting.deref = machine.accepting := Slice.ext _ _ (by
    simpa only [Vec.deref, Slice.from_val, Vec.val] using congrArg Slice.val haccepting.symm)
  unfold ownedView
  rw [hrows, happ, hacc]

def modelMode : tree_pair.Mode → Optimized.TreePair.Mode
  | .Independent => .independent
  | .Linked => .linked

def modelOperation : tree_pair.Operation → Optimized.TreePair.Operation
  | .Union => .union
  | .Intersection => .intersection

def language (nm : Option Nat → Sym) (machine : Machine) (valid : TreeAutomataNative.Valid machine) :
    Set GTerm := (TreeAutomataNative.model nm machine valid).language

inductive ExpressionAt (nm : Option Nat → Sym) : tree_pair.Expr → Family → Prop where
  | empty : ExpressionAt nm .Empty .empty
  | leaf {mode : tree_pair.Mode} {left right : OwnedMachine}
      (hl : TreeAutomataNative.Valid (ownedView left)) (hr : TreeAutomataNative.Valid (ownedView right)) :
    ExpressionAt nm (.Leaf mode left right)
      (.leaf (modelMode mode) (language nm (ownedView left) hl) (language nm (ownedView right) hr))
  | gate {operation : tree_pair.Operation} {left right : tree_pair.Expr} {lmodel rmodel : Family} :
    ExpressionAt nm left lmodel → ExpressionAt nm right rmodel →
      ExpressionAt nm (.Gate operation left right) (.gate (modelOperation operation) lmodel rmodel)

structure ReportAt (nm : Option Nat → Sym) (report : tree_pair.Report) (family : Family) : Prop where
  expression : ExpressionAt nm report.expression family
  nodes : report.nodes.val = family.nodes
  depth : report.depth.val = family.depth
  depthBound : report.depth.val ≤ 64

theorem empty_spec (nm : Option Nat → Sym) :
    tree_pair.Report.empty ⦃ report => ReportAt nm report .empty ⦄ :=
  (WP.spec_ok _).mpr ⟨.empty, rfl, rfl, by decide⟩

private theorem language_congr (nm : Option Nat → Sym) {a b : Machine} (he : a = b)
    (ha : TreeAutomataNative.Valid a) (hb : TreeAutomataNative.Valid b) :
    language nm a ha = language nm b hb := by
  subst b
  rfl

theorem clause_spec (nm : Option Nat → Sym) (mode : tree_pair.Mode) (left right : Machine)
    (hl : TreeAutomataNative.Valid left) (hr : TreeAutomataNative.Valid right) :
    tree_pair.Report.clause mode left right ⦃ report =>
      ReportAt nm report (.leaf (modelMode mode) (language nm left hl) (language nm right hr)) ⦄ := by
  unfold tree_pair.Report.clause
  step with snapshot_spec left as ⟨leftOwned, hleft⟩
  step with snapshot_spec right as ⟨rightOwned, hright⟩
  have hl' : TreeAutomataNative.Valid (ownedView leftOwned) := hleft.symm ▸ hl
  have hr' : TreeAutomataNative.Valid (ownedView rightOwned) := hright.symm ▸ hr
  rw [← language_congr nm hleft hl' hl, ← language_congr nm hright hr' hr]
  exact ⟨.leaf hl' hr', rfl, rfl, by change 1 ≤ 64; decide⟩

def CombinationAt (nm : Option Nat → Sym) (left right : tree_pair.Report)
    (lmodel rmodel : Family) (operation : tree_pair.Operation) (capacity : Usize) :
    tree_pair.Combination → Prop
  | .Exact report => ReportAt nm report (.gate (modelOperation operation) lmodel rmodel) ∧ report.nodes.val ≤ capacity.val
  | .Refused oldLeft oldRight limit => oldLeft = left ∧ oldRight = right ∧
    match limit with
    | .Nodes => capacity.val < 1 + lmodel.nodes + rmodel.nodes
    | .Depth => 64 < 1 + max lmodel.depth rmodel.depth

private theorem combine_spec (nm : Option Nat → Sym) (left right : tree_pair.Report)
    (lmodel rmodel : Family) (operation : tree_pair.Operation) (capacity : Usize)
    (hl : ReportAt nm left lmodel) (hr : ReportAt nm right rmodel) :
    tree_pair.Report.combine left right operation capacity ⦃
      CombinationAt nm left right lmodel rmodel operation capacity ⦄ := by
  have hnL := hl.nodes
  have hnR := hr.nodes
  have hdL := hl.depth
  have hdR := hr.depth
  unfold tree_pair.Report.combine
  split
  · have hn : capacity.val ≤ left.nodes.val := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨rfl, rfl, by omega⟩
  · have hn : left.nodes.val < capacity.val := by scalar_tac
    step with Usize.sub_spec (x := capacity) (y := left.nodes) (by scalar_tac) as ⟨room, hroom⟩
    split
    · have hright : room.val ≤ right.nodes.val := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨rfl, rfl, by omega⟩
    · have hright : right.nodes.val < room.val := by scalar_tac
      have htotal : 1 + left.nodes.val + right.nodes.val ≤ capacity.val := by omega
      have max_spec :
          (if left.depth >= right.depth then ok left.depth else ok right.depth) ⦃ depth =>
            depth.val = max left.depth.val right.depth.val ⦄ := by
        split
        · exact (WP.spec_ok _).mpr (Nat.max_eq_left (by scalar_tac)).symm
        · exact (WP.spec_ok _).mpr (Nat.max_eq_right (by scalar_tac)).symm
      step with max_spec as ⟨depth, hdepth⟩
      split
      · have hd : 64 ≤ depth.val := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨rfl, rfl, by rw [← hdL, ← hdR, ← hdepth]; omega⟩
      · have hd : depth.val < 64 := by scalar_tac
        step with Usize.add_spec (x := 1#usize) (y := left.nodes) (by scalar_tac) as ⟨first, hfirst⟩
        step with Usize.add_spec (x := first) (y := right.nodes) (by scalar_tac) as ⟨nodes, hnodes⟩
        step with Usize.add_spec (x := 1#usize) (y := depth) (by scalar_tac) as ⟨newDepth, hnewDepth⟩
        refine ⟨⟨.gate hl.expression hr.expression, ?_, ?_, ?_⟩, ?_⟩
        · change nodes.val = 1 + lmodel.nodes + rmodel.nodes
          omega
        · change newDepth.val = 1 + max lmodel.depth rmodel.depth
          simp only [hnewDepth, hdepth, hdL, hdR]
        · change newDepth.val ≤ 64
          omega
        · change nodes.val ≤ capacity.val
          omega

theorem union_spec (nm : Option Nat → Sym) (left right : tree_pair.Report)
    (lmodel rmodel : Family) (capacity : Usize) (hl : ReportAt nm left lmodel) (hr : ReportAt nm right rmodel) :
    tree_pair.Report.union left right capacity ⦃ CombinationAt nm left right lmodel rmodel .Union capacity ⦄ :=
  combine_spec nm left right lmodel rmodel .Union capacity hl hr

theorem intersection_spec (nm : Option Nat → Sym) (left right : tree_pair.Report)
    (lmodel rmodel : Family) (capacity : Usize) (hl : ReportAt nm left lmodel) (hr : ReportAt nm right rmodel) :
    tree_pair.Report.intersection left right capacity ⦃ CombinationAt nm left right lmodel rmodel .Intersection capacity ⦄ :=
  combine_spec nm left right lmodel rmodel .Intersection capacity hl hr

def Decides (truth : Prop) : core.result.Result Bool tree_automata.TermError → Prop
  | .Ok yes => yes = true ↔ truth
  | .Err .Malformed => False
  | .Err .VisitLimit | .Err .DepthLimit => True

private theorem Decides.congr {truth equivalent : Prop} {answer : core.result.Result Bool tree_automata.TermError}
    (h : Decides truth answer) (eq : truth ↔ equivalent) : Decides equivalent answer := by
  cases answer with
  | Ok _ => exact h.trans eq
  | Err error => cases error <;> exact h

private theorem accepts_ground_spec (nm : Option Nat → Sym) (machine : Machine)
    (hv : TreeAutomataNative.Valid machine) (arena : store.Store) (handle : store.TermId)
    (term : GTerm) (work : Usize) (hnm : Function.Injective nm) (hi : Inv arena)
    (hterm : GroundAt nm arena.nodes.val handle.val term) (hroom : Room arena work.val) :
    tree_automata.accepts machine arena handle work ⦃ result next =>
      UnchangedWithin arena next work result.2 ∧ Decides (term ∈ language nm machine hv) result.1 ⦄ := by
  refine WP.spec_mono (TreeAutomataNative.accepts_spec hnm machine hv arena handle work hi hroom) ?_
  rintro ⟨⟨answer, remaining⟩, next⟩ ⟨hb, ha⟩
  refine ⟨hb, ?_⟩
  cases answer with
  | Ok accepted =>
    obtain ⟨actual, hactual, haccepted⟩ := ha
    have he := hterm.unique hactual
    subst actual
    exact ⟨fun h => haccepted.symm.trans h, fun h => haccepted.trans h⟩
  | Err error =>
    cases error with
    | Malformed => exact ha ⟨term, hterm⟩
    | VisitLimit | DepthLimit => exact trivial

private def permitted (mode : tree_pair.Mode) (l r : GTerm) : Prop :=
  match modelMode mode with
  | .independent => True
  | .linked => l = r

private theorem allows_spec (mode : tree_pair.Mode) (equal : Bool) (l r : GTerm) (hequal : equal = true ↔ l = r) :
    tree_pair.allows mode equal ⦃ allows => allows = true ↔ permitted mode l r ⦄ := by
  unfold tree_pair.allows
  cases mode with
  | Independent => exact (WP.spec_ok _).mpr (by simp [permitted, modelMode])
  | Linked => exact (WP.spec_ok _).mpr hequal

private theorem accepts_clause_spec (nm : Option Nat → Sym) (mode : tree_pair.Mode)
    (leftDomain rightDomain : Machine) (hl : TreeAutomataNative.Valid leftDomain) (hr : TreeAutomataNative.Valid rightDomain)
    (arena : store.Store) (left right : store.TermId) (l r : GTerm) (equal : Bool) (work : Usize)
    (hnm : Function.Injective nm) (hi : Inv arena) (hroom : Room arena work.val)
    (hleft : GroundAt nm arena.nodes.val left.val l) (hright : GroundAt nm arena.nodes.val right.val r)
    (hequal : equal = true ↔ l = r) :
    tree_pair.accepts_clause mode leftDomain rightDomain arena left right equal work ⦃ result next =>
      UnchangedWithin arena next work result.2 ∧
        Decides ((l, r) ∈ Optimized.TreePair.clause (modelMode mode)
          (language nm leftDomain hl) (language nm rightDomain hr)) result.1 ⦄ := by
  let leftOK := l ∈ language nm leftDomain hl
  let rightOK := r ∈ language nm rightDomain hr
  let allowed := permitted mode l r
  have hclause : ((l, r) ∈ Optimized.TreePair.clause (modelMode mode)
      (language nm leftDomain hl) (language nm rightDomain hr)) ↔ leftOK ∧ rightOK ∧ allowed := Iff.rfl
  unfold tree_pair.accepts_clause
  step with allows_spec mode equal l r hequal as ⟨allowedCheck, hallowedCheck⟩
  split
  · rename_i hallowed
    have hp : allowed := hallowedCheck.mp hallowed
    step with accepts_ground_spec nm leftDomain hl arena left l work hnm hi hleft hroom
      as ⟨answer, leftWork, middle, hread, hanswer⟩
    cases answer with
    | Err error => cases error <;> exact (WP.spec_ok _).mpr ⟨hread, hanswer⟩
    | Ok accepted =>
      dsimp only
      split
      · rename_i htrue
        have hlYes : leftOK := hanswer.mp htrue
        have hr' : GroundAt nm middle.nodes.val right.val r := by rwa [hread.2.nodes]
        refine WP.spec_mono (accepts_ground_spec nm rightDomain hr middle right r leftWork hnm
          hread.2.inv hr' (hread.room hroom)) ?_
        rintro ⟨⟨result, rem⟩, after⟩ ⟨hreadR, hanswerR⟩
        refine ⟨hread.trans hreadR, hanswerR.congr ?_⟩
        change rightOK ↔ _
        rw [hclause]
        simp [hlYes, hp]
      · rename_i hfalse
        have hleftNo : ¬leftOK := fun hlYes => hfalse (hanswer.mpr hlYes)
        exact (WP.spec_ok _).mpr ⟨hread, fun he => (hfalse he).elim, fun hm => (hleftNo (hclause.mp hm).1).elim⟩
  · rename_i hblocked
    have hno : ¬allowed := fun hp => hblocked (hallowedCheck.mpr hp)
    refine (WP.spec_ok _).mpr ⟨UnchangedWithin.refl arena hi work, ?_⟩
    change false = true ↔ _
    rw [hclause]
    simp [hno]

private def stopOn : tree_pair.Operation → Bool → Bool
  | .Union, value => value
  | .Intersection, value => !value

private theorem decided_spec (operation : tree_pair.Operation) (answer : Bool) :
    tree_pair.decided operation answer ⦃ stop => stop = stopOn operation answer ⦄ := by
  cases operation <;> exact (WP.spec_ok _).mpr rfl

private theorem gate_done (operation : tree_pair.Operation) (left right : Family) (l r : GTerm)
    (answer : Bool) (hanswer : Decides ((l, r) ∈ left.den) (.Ok answer)) (hstop : stopOn operation answer = true) :
    Decides ((l, r) ∈ (Family.gate (modelOperation operation) left right).den) (.Ok answer) := by
  cases operation <;> cases answer <;>
    simp [stopOn, Decides, Family.den, modelOperation, Optimized.TreePair.combine] at hanswer hstop ⊢
  all_goals simp [hanswer]

private theorem gate_continues (operation : tree_pair.Operation) (left right : Family) (l r : GTerm)
    (answer : Bool) (hanswer : Decides ((l, r) ∈ left.den) (.Ok answer)) (hstep : ¬stopOn operation answer = true) :
    ((l, r) ∈ right.den) ↔ ((l, r) ∈ (Family.gate (modelOperation operation) left right).den) := by
  cases operation <;> cases answer <;>
    simp [stopOn, Decides, Family.den, modelOperation, Optimized.TreePair.combine] at hanswer hstep ⊢
  all_goals simp [hanswer]

private theorem debit {before after : store.Store} {work remaining : Usize}
    (hspent : remaining.val + 1 = work.val) (hread : Reads before after 1) :
    UnchangedWithin before after work remaining :=
  ⟨by omega, hread.mono (by omega)⟩

private theorem evaluate_spec (nm : Option Nat → Sym) (expression : tree_pair.Expr) (family : Family)
    (hat : ExpressionAt nm expression family) (arena : store.Store) (left right : store.TermId)
    (l r : GTerm) (equal : Bool) (work : Usize) (hnm : Function.Injective nm) (hequal : equal = true ↔ l = r)
    (hi : Inv arena) (hroom : Room arena work.val)
    (hl : GroundAt nm arena.nodes.val left.val l) (hr : GroundAt nm arena.nodes.val right.val r) :
    tree_pair.evaluate expression arena left right equal work ⦃ result next =>
      UnchangedWithin arena next work result.2 ∧ Decides ((l, r) ∈ family.den) result.1 ⦄ := by
  induction hat generalizing arena work with
  | empty =>
    unfold tree_pair.evaluate
    split
    · exact (WP.spec_ok _).mpr ⟨UnchangedWithin.refl arena hi work, trivial⟩
    · step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨remainder, hremaining⟩
      have hspent : remainder.val + 1 = work.val := by scalar_tac
      exact ⟨debit hspent (Reads.refl arena hi 1), by simp [Decides, Family.den]⟩
  | @leaf mode leftDomain rightDomain hvalidL hvalidR =>
    unfold tree_pair.evaluate
    split
    · exact (WP.spec_ok _).mpr ⟨UnchangedWithin.refl arena hi work, trivial⟩
    · step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨remainder, hremaining⟩
      have hspent : remainder.val + 1 = work.val := by scalar_tac
      have hbudget := debit hspent (Reads.refl arena hi 1)
      step with owned_view_spec leftDomain as ⟨lv, hlv⟩
      step with owned_view_spec rightDomain as ⟨rv, hrv⟩
      subst lv rv
      refine WP.spec_mono (accepts_clause_spec nm mode (ownedView leftDomain) (ownedView rightDomain)
        hvalidL hvalidR arena
        left right l r equal remainder hnm hi (hbudget.room hroom) hl hr hequal) ?_
      rintro ⟨⟨answer, rem⟩, next⟩ ⟨hread, hanswer⟩
      exact ⟨hbudget.trans hread, hanswer⟩
  | @gate operation leftExpr rightExpr lmodel rmodel _ _ ihL ihR =>
    unfold tree_pair.evaluate
    split
    · exact (WP.spec_ok _).mpr ⟨UnchangedWithin.refl arena hi work, trivial⟩
    · step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨remainder, hremaining⟩
      have hspent : remainder.val + 1 = work.val := by scalar_tac
      have hbudget := debit hspent (Reads.refl arena hi 1)
      step with ihL arena remainder hi (hbudget.room hroom) hl hr as ⟨answer, leftWork, middle, hread, hanswer⟩
      have hpaid := hbudget.trans hread
      cases answer with
      | Err error => cases error <;> exact (WP.spec_ok _).mpr ⟨hpaid, hanswer⟩
      | Ok accepted =>
        step with decided_spec operation accepted as ⟨stop, hstop⟩
        split
        · rename_i hdecided
          exact (WP.spec_ok _).mpr ⟨hpaid, gate_done operation lmodel rmodel l r accepted hanswer (hstop ▸ hdecided)⟩
        · rename_i hcontinue
          have he := gate_continues operation lmodel rmodel l r accepted hanswer (hstop ▸ hcontinue)
          have hlf : GroundAt nm middle.nodes.val left.val l := by rwa [hread.2.nodes]
          have hrf : GroundAt nm middle.nodes.val right.val r := by rwa [hread.2.nodes]
          refine WP.spec_mono (ihR middle leftWork hread.2.inv (hpaid.room hroom) hlf hrf) ?_
          rintro ⟨⟨value, rem⟩, next⟩ ⟨hreadR, hvalue⟩
          exact ⟨hpaid.trans hreadR, hvalue.congr he⟩

/-- Bounded membership checks the original ground endpoints and preserves
their arena. Every returned Boolean decides the exact family relation. -/
theorem contains_spec (nm : Option Nat → Sym) (report : tree_pair.Report) (family : Family)
    (hat : ReportAt nm report family) (arena : store.Store) (left right : store.TermId)
    (l r : GTerm) (work : Usize) (hnm : Function.Injective nm) (hi : Inv arena) (hroom : Room arena work.val)
    (hl : GroundAt nm arena.nodes.val left.val l) (hr : GroundAt nm arena.nodes.val right.val r) :
    tree_pair.Report.contains report arena left right work ⦃ result next =>
      UnchangedWithin arena next work result.2 ∧ Decides ((l, r) ∈ family.den) result.1 ⦄ := by
  unfold tree_pair.Report.contains
  split
  · exact (WP.spec_ok _).mpr ⟨UnchangedWithin.refl arena hi work, trivial⟩
  · step with same_spec arena left right hi (hroom.mono (by scalar_tac)) as ⟨equal, middle, he, hreads⟩
    step with Usize.sub_spec (x := work) (y := 1#usize) (by scalar_tac) as ⟨remainder, hremaining⟩
    have hspent : remainder.val + 1 = work.val := by scalar_tac
    have hbudget := debit hspent ⟨hreads.inv, hreads.nodes, hreads.tbl, hreads.ticks.le⟩
    have hterm : left.val = right.val ↔ l = r := by
      constructor
      · intro heq
        exact hl.unique (heq ▸ hr)
      · intro heq
        subst r
        exact Repr.inj hnm hi.nodesOK hl.repr hr.repr
    have hequal : equal = true ↔ l = r := by simp only [he, decide_eq_true_eq, hterm]
    have hleft : GroundAt nm middle.nodes.val left.val l := by rwa [hreads.nodes]
    have hright : GroundAt nm middle.nodes.val right.val r := by rwa [hreads.nodes]
    refine WP.spec_mono (evaluate_spec nm report.expression family hat.expression middle left right
      l r equal remainder hnm hequal hreads.inv (hbudget.room hroom) hleft hright) ?_
    rintro ⟨⟨result, rem⟩, next⟩ ⟨hread, hresult⟩
    exact ⟨hbudget.trans hread, hresult⟩

end RwLogVerified.TreePair
