import RwLogVerified.WordPairUnion

/-! # Ordered checked compilation of word-pair disjunctions -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.WordPairUnionSource

open WordPlan (Reads SymbolsAt)
open WordPairUnion (ClausesAt UnionAt den den_append den_nil den_singleton)
open WordPairRestriction (ReportAt)


variable {nm : Option Nat → Sym} {names : Nat → Name}

def leaves : Rel → List Rel
  | .zero => []
  | .or l r => leaves l ++ leaves r
  | q => [q]

/-- The number of administrative source-tree visits, treating a checked
word-pair leaf as one visit. -/
def treeNodes : Rel → Nat
  | .or l r => 1 + treeNodes l + treeNodes r
  | _ => 1

theorem den_leaves (P : Program) (q : Rel) : den ((leaves q).map P.pairs) = P.pairs q := by
  induction q with
  | or l r hl hr =>
    change den ((leaves l ++ leaves r).map P.pairs) = P.pairs l ∪ P.pairs r
    rw [List.map_append, den_append, hl, hr]
  | zero => exact den_nil
  | span | seq | and | conv | call => exact den_singleton _

private theorem treeNodes_pos (q : Rel) : 0 < treeNodes q := by
  cases q <;> simp [treeNodes]

private theorem leaf_at {arena : store.Store} {raw : eval.Expr} {q : Rel}
    (h : ExprAt nm names arena raw q) (hzero : raw ≠ .Zero)
    (hor : ∀ l r, raw ≠ .Or l r) : leaves q = [q] ∧ treeNodes q = 1 := by
  cases h with
  | zero => exact (hzero rfl).elim
  | or _ _ => exact (hor _ _ rfl).elim
  | span | seq | and | conv | call => exact ⟨rfl, rfl⟩

private inductive PendingAt (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (cells : List word_pair_union_source.Pending) : Option Usize → List Rel → Prop
  | nil : PendingAt nm names arena cells none []
  | cons {index : Usize} {q : Rel} {tail : List Rel} {cell : word_pair_union_source.Pending} :
      cells[index.val]? = some cell → ExprAt nm names arena cell.expr q →
      PendingAt nm names arena cells cell.previous tail → PendingAt nm names arena cells (some index) (q :: tail)

private theorem PendingAt.append {arena : store.Store} {cells : List word_pair_union_source.Pending}
    {top : Option Usize} {pending : List Rel}
    (h : PendingAt nm names arena cells top pending) (new : List word_pair_union_source.Pending) :
    PendingAt nm names arena (cells ++ new) top pending := by
  induction h with
  | nil => exact .nil
  | cons hcell hExpr _ ih =>
    have hi := (List.getElem?_eq_some_iff.mp hcell).1
    exact .cons ((List.getElem?_append_left hi).trans hcell) hExpr ih

private theorem PendingAt.extends {arena next : store.Store} {cells : List word_pair_union_source.Pending}
    {top : Option Usize} {pending : List Rel} (h : PendingAt nm names arena cells top pending)
    (hnext : Extends arena next) : PendingAt nm names next cells top pending := by
  induction h with
  | nil => exact .nil
  | cons hcell hexpr _ ih => exact .cons hcell (hexpr.extends hnext) ih

private abbrev StackAt (nm : Option Nat → Sym) (names : Nat → Name) (arena : store.Store)
    (stack : word_pair_union_source.Stack) (pending : List Rel) : Prop :=
  PendingAt nm names arena stack.cells.val stack.top pending

private theorem push_spec {arena : store.Store} {pending : List Rel} {q : Rel}
    (stack : word_pair_union_source.Stack) (raw : eval.Expr) (h : StackAt nm names arena stack pending)
    (hexpr : ExprAt nm names arena raw q) (hroom : stack.cells.val.length < Usize.max) :
    word_pair_union_source.Stack.push stack raw ⦃ out =>
      StackAt nm names arena out (q :: pending) ∧ out.cells.val.length = stack.cells.val.length + 1 ⦄ := by
  unfold word_pair_union_source.Stack.push
  let cell : word_pair_union_source.Pending := ⟨raw, stack.top⟩
  step with Vec.push_spec stack.cells cell hroom as ⟨cells, hcells⟩
  constructor
  · change PendingAt nm names arena cells.val (some stack.cells.len) (q :: pending)
    rw [hcells]
    refine .cons (cell := cell) ?_ hexpr (h.append [cell])
    rw [Vec.len_val]
    simp [cell]
  · simp [hcells]

private theorem pop_spec {arena : store.Store} {pending : List Rel}
    (stack : word_pair_union_source.Stack) (index : Usize) (h : StackAt nm names arena stack pending)
    (htop : stack.top = some index) :
    word_pair_union_source.Stack.pop stack index ⦃ rest raw =>
      ∃ q tail, pending = q :: tail ∧ ExprAt nm names arena raw q ∧
        StackAt nm names arena rest tail ∧ rest.cells = stack.cells ⦄ := by
  have htopAt : PendingAt nm names arena stack.cells.val (some index) pending := htop ▸ h
  cases htopAt with
  | cons hcell hexpr hrest =>
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hcell
    unfold word_pair_union_source.Stack.pop
    simp only [Vec.index_slice_index]
    step with Vec.index_usize_spec stack.cells index hi as ⟨out, hout⟩
    rw [hout.trans he]
    exact ⟨_, _, rfl, hexpr, hrest⟩

private theorem empty_stack {arena : store.Store} {pending : List Rel}
    {stack : word_pair_union_source.Stack} (h : StackAt nm names arena stack pending)
    (htop : stack.top = none) : pending = [] := by
  have hAt : PendingAt nm names arena stack.cells.val none pending := htop ▸ h
  cases hAt
  rfl

private def ClauseOutcome (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (accepted : List Rel) (cap : Usize) (old : Usize) (clauses : Vec word_pair_source.Report)
    (attempted : Usize) (refusal : Option word_pair_union_source.Refusal) : Prop :=
  match refusal with
  | none => attempted.val = old.val + 1 ∧ ClausesAt nm clauses.val ((accepted ++ [q]).map P.pairs)
  | some .ClauseLimit => attempted.val = old.val ∧ attempted.val = cap.val
  | some .TreeLimit => False
  | some _ => attempted.val = old.val + 1

private theorem append_clause_spec (arena : store.Store) (definitions : Slice eval.Expr)
    (leaf : eval.Expr) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (limits : word_pair_union_source.Limits) (clauses : Vec word_pair_source.Report) (attempted : Usize)
    (P : Program) (q : Rel) (accepted : List Rel) (hi : Inv arena)
    (hP : ProgramAt nm names arena definitions P) (hq : ExprAt nm names arena leaf q)
    (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hclauses : ClausesAt nm clauses.val (accepted.map P.pairs))
    (hattempted : attempted.val = clauses.val.length) (hcap : attempted.val ≤ limits.clauses.val)
    (hroom : attempted.val < limits.clauses.val → Room arena (WordPairSource.compileBudget states.val.length)) :
    word_pair_union_source.append_clause arena definitions leaf states symbols limits clauses attempted
      ⦃ result out =>
        let (next, count, refusal) := result
        count.val ≤ limits.clauses.val ∧ count.val ≤ attempted.val + 1 ∧
          Reads arena out ((count.val - attempted.val) * WordPairSource.compileBudget states.val.length) ∧
          ClauseOutcome nm P q accepted limits.clauses attempted next count refusal ⦄ := by
  unfold word_pair_union_source.append_clause
  dsimp only
  split
  · have hf : attempted.val = limits.clauses.val := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨hcap, Nat.le_add_right _ _, Reads.refl arena hi _, rfl, hf⟩
  · have hf : attempted.val < limits.clauses.val := by scalar_tac
    step with Usize.add_spec (x := attempted) (y := 1#usize) (by scalar_tac) as ⟨count, hcount⟩
    step with WordPairSource.try_report_spec arena definitions leaf states symbols limits.rows limits.pairs
      P q hi hP hq hnames hs (hroom hf) as ⟨result, out, hread, hresult⟩
    have hread' : Reads arena out ((count.val - attempted.val) * WordPairSource.compileBudget states.val.length) := by
      simpa only [hcount, Nat.add_sub_cancel_left, Nat.one_mul] using hread
    have hbound : count.val ≤ limits.clauses.val := by omega
    have hinc : count.val ≤ attempted.val + 1 := by omega
    cases result with
    | Unsupported | StateLimit | ProductLimit =>
      exact (WP.spec_ok _).mpr ⟨hbound, hinc, hread', hcount⟩
    | Exact report =>
      have hr : ReportAt nm (P.pairs q) report := ⟨hresult.checked, hresult.alphabet, hresult.exact⟩
      step with Vec.push_spec clauses report (by scalar_tac) as ⟨next, hnext⟩
      refine ⟨hbound, hinc, hread', hcount, ?_⟩
      rw [hnext, List.map_append, List.map_singleton]
      exact List.rel_append hclauses (.cons hr .nil)

private theorem length_le_nodes (pending : List Rel) :
    pending.length ≤ (pending.map treeNodes).sum := by
  induction pending with
  | nil => simp
  | cons head tail ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := treeNodes_pos head
    omega

private abbrev Cursor := Option Usize × store.Store × Usize × Usize ×
  Vec word_pair_union_source.Pending × Vec word_pair_source.Report

private abbrev Finished := store.Store × Usize × Usize × Vec word_pair_source.Report ×
  Option word_pair_union_source.Refusal

/-- One visit and one administrative record per scheduled outer tree node. -/
private structure PrefixAt (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (initial : store.Store) (limits : word_pair_union_source.Limits)
    (perClause : Nat) (cursor : Cursor) (accepted pending : List Rel) : Prop where
  stack : PendingAt nm names cursor.2.1 cursor.2.2.2.2.1.val cursor.1 pending
  clauses : ClausesAt nm cursor.2.2.2.2.2.val (accepted.map P.pairs)
  scheduled : cursor.2.2.1.val + pending.length = cursor.2.2.2.2.1.val.length
  nodesBound : cursor.2.2.2.2.1.val.length ≤ limits.nodes.val
  attempts : cursor.2.2.2.1.val = cursor.2.2.2.2.2.val.length
  clausesBound : cursor.2.2.2.1.val ≤ limits.clauses.val
  attemptVisits : cursor.2.2.2.1.val ≤ cursor.2.2.1.val
  source : leaves q = accepted ++ pending.flatMap leaves
  nodesExact : cursor.2.2.1.val + (pending.map treeNodes).sum = treeNodes q
  reads : Reads initial cursor.2.1 (cursor.2.2.2.1.val * perClause)

private def StopAt (nm : Option Nat → Sym) (P : Program) (q : Rel) (limits : word_pair_union_source.Limits)
    (visited attempted : Usize) (clauses : Vec word_pair_source.Report)
    (stop : Option word_pair_union_source.Refusal) : Prop :=
  match stop with
  | none => visited.val = treeNodes q ∧ attempted.val = (leaves q).length ∧
      ClausesAt nm clauses.val ((leaves q).map P.pairs)
  | some .TreeLimit => limits.nodes.val < treeNodes q
  | some .ClauseLimit => attempted.val = limits.clauses.val
  | some _ => 0 < attempted.val

private structure FinishedAt (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (initial : store.Store) (limits : word_pair_union_source.Limits) (perClause : Nat)
    (finished : Finished) : Prop where
  read : Reads initial finished.1 (finished.2.2.1.val * perClause)
  visitedCapacity : finished.2.1.val ≤ limits.nodes.val
  visitedSource : finished.2.1.val ≤ treeNodes q
  attemptedCapacity : finished.2.2.1.val ≤ limits.clauses.val
  attemptedVisits : finished.2.2.1.val ≤ finished.2.1.val
  stop : StopAt nm P q limits finished.2.1 finished.2.2.1 finished.2.2.2.1 finished.2.2.2.2

private def BodyAt (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (initial : store.Store) (limits : word_pair_union_source.Limits)
    (perClause : Nat) (visited : Usize) : ControlFlow Cursor Finished → Prop
  | .done finished => FinishedAt nm P q initial limits perClause finished
  | .cont next => (∃ accepted pending, PrefixAt nm names P q initial limits perClause next accepted pending) ∧
      limits.nodes.val - next.2.2.1.val < limits.nodes.val - visited.val

private theorem leaf_step_spec (definitions : Slice eval.Expr) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (limits : word_pair_union_source.Limits)
    (P : Program) (q : Rel) (initial : store.Store)
    (hP : ProgramAt nm names initial definitions P) (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hroom : Room initial (limits.clauses.val * WordPairSource.compileBudget states.val.length))
    (cursor : Cursor) (accepted tail : List Rel) (source : Rel) (leaf : eval.Expr)
    (rest : word_pair_union_source.Stack) (nextVisit : Usize)
    (hp : PrefixAt nm names P q initial limits (WordPairSource.compileBudget states.val.length)
      cursor accepted (source :: tail))
    (hrest : StackAt nm names cursor.2.1 rest tail) (hcells : rest.cells = cursor.2.2.2.2.1)
    (hat : ExprAt nm names cursor.2.1 leaf source) (hLeaf : leaves source = [source])
    (hNode : treeNodes source = 1) (hvisit : nextVisit.val = cursor.2.2.1.val + 1) :
    (do
      let ((nextClauses, attempted, reason), out) ← word_pair_union_source.append_clause
        cursor.2.1 definitions leaf states symbols limits cursor.2.2.2.2.2 cursor.2.2.2.1
      match reason with
      | none => ok (cont (rest.top, out, nextVisit, attempted, rest.cells, nextClauses))
      | some _ => ok (done (out, nextVisit, attempted, nextClauses, reason))) ⦃ result =>
        BodyAt nm names P q initial limits (WordPairSource.compileBudget states.val.length)
          cursor.2.2.1 result ⦄ := by
  let per := WordPairSource.compileBudget states.val.length
  have hrestCount := hp.scheduled
  simp only [List.length_cons] at hrestCount
  have hsize := hp.nodesBound
  have hnodes := hp.nodesExact
  simp only [List.map_cons, List.sum_cons, hNode] at hnodes
  have hcapacity : nextVisit.val ≤ limits.nodes.val := by omega
  have hsource : nextVisit.val ≤ treeNodes q := by omega
  have hprior := hp.attemptVisits
  have hnextRoom (hlt : cursor.2.2.2.1.val < limits.clauses.val) : Room cursor.2.1 per := by
    apply hp.reads.room
    apply hroom.mono
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right per hlt
  step with append_clause_spec cursor.2.1 definitions leaf states symbols limits cursor.2.2.2.2.2 cursor.2.2.2.1
    P source accepted hp.reads.inv (hP.extends hp.reads.extends) hat hnames hs hp.clauses hp.attempts hp.clausesBound
    hnextRoom as ⟨next, count, reason, out, hpost⟩
  obtain ⟨hcountCap, hcountMax, hread, hout⟩ := hpost
  have hcountVisits : count.val ≤ nextVisit.val := by omega
  have hcountMin : cursor.2.2.2.1.val ≤ count.val := by
    cases reason with
    | none => have h := hout.1; omega
    | some reason =>
      cases reason <;> simp only [ClauseOutcome] at hout
      all_goals omega
  have hread' : Reads initial out (count.val * per) := by
    have ht := hp.reads.trans hread
    rw [← Nat.add_mul, Nat.add_sub_of_le hcountMin] at ht
    exact ht
  cases reason with
  | none =>
    have hcountEq : count.val = next.val.length := by
      have hl := hout.2.length_eq
      have ho := hp.clauses.length_eq
      simp only [List.length_map, List.length_append, List.length_singleton] at ho hl
      have he := hout.1
      have ha := hp.attempts
      omega
    rw [WP.spec_ok]
    refine ⟨⟨accepted ++ [source], tail, ?_⟩, by dsimp only; omega⟩
    refine ⟨hrest.extends hread.extends, hout.2, ?_, ?_, hcountEq, hcountCap, hcountVisits, ?_, ?_, hread'⟩
    · dsimp only
      rw [hcells]
      omega
    · rw [hcells]
      exact hsize
    · have he := hp.source
      simp only [List.flatMap_cons, hLeaf, List.append_assoc] at he ⊢
      exact he
    · dsimp only
      omega
  | some reason =>
    rw [WP.spec_ok]
    refine ⟨hread', hcapacity, hsource, hcountCap, hcountVisits, ?_⟩
    cases reason <;> simp only [ClauseOutcome, StopAt] at hout ⊢
    all_goals omega

private theorem body_spec (definitions : Slice eval.Expr) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (limits : word_pair_union_source.Limits)
    (P : Program) (q : Rel) (initial : store.Store)
    (hP : ProgramAt nm names initial definitions P) (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hroom : Room initial (limits.clauses.val * WordPairSource.compileBudget states.val.length))
    (cursor : Cursor) (hPrefix : ∃ accepted pending,
      PrefixAt nm names P q initial limits (WordPairSource.compileBudget states.val.length) cursor accepted pending) :
    word_pair_union_source.try_report_loop.body definitions states symbols
      limits.nodes limits.clauses limits.rows limits.pairs cursor.1 cursor.2.1 cursor.2.2.1 cursor.2.2.2.1
      cursor.2.2.2.2.1 cursor.2.2.2.2.2 ⦃ result =>
        BodyAt nm names P q initial limits (WordPairSource.compileBudget states.val.length)
          cursor.2.2.1 result ⦄ := by
  obtain ⟨top, arena, visited, attempted, cells, clauses⟩ := cursor
  obtain ⟨accepted, pending, hp⟩ := hPrefix
  unfold word_pair_union_source.try_report_loop.body
  dsimp only
  have hcap := hp.nodesBound
  have hattempted := hp.attempts
  have hscheduled := hp.scheduled
  have hnodes := hp.nodesExact
  have hvisit := hp.attemptVisits
  have hsource := hp.source
  dsimp only at hcap hattempted hscheduled hnodes hvisit
  cases top with
  | none =>
    have hnil := empty_stack (stack := ⟨cells, none⟩) hp.stack rfl
    subst pending
    have hparse : leaves q = accepted := by simpa using hsource
    have hvisited : visited.val = treeNodes q := by simpa using hnodes
    have hcount := hp.clauses.length_eq
    rw [List.length_map, ← hparse, ← hattempted] at hcount
    have hclauses := hp.clauses
    rw [← hparse] at hclauses
    rw [WP.spec_ok]
    refine ⟨hp.reads, ?_, hvisited.le, hp.clausesBound, hvisit, hvisited, hcount, hclauses⟩
    simp only [List.length_nil, Nat.add_zero] at hscheduled
    change visited.val ≤ limits.nodes.val
    omega
  | some index =>
    step with pop_spec ⟨cells, some index⟩ index hp.stack rfl
      as ⟨rest, raw, current, tail, hpending, hcurrent, hrest, hcells⟩
    subst pending
    simp only [List.length_cons] at hscheduled
    simp only [List.map_cons, List.sum_cons] at hnodes
    have hlt : visited.val < limits.nodes.val := by omega
    step with Usize.add_spec (x := visited) (y := 1#usize) (by scalar_tac) as ⟨nextVisit, hnext⟩
    have hwithin : nextVisit.val ≤ limits.nodes.val := by omega
    have hbefore : nextVisit.val ≤ treeNodes q := by have := treeNodes_pos current; omega
    cases raw with
    | Zero =>
      have he : current = .zero := by cases hcurrent; rfl
      subst current
      rw [WP.spec_ok]
      refine ⟨⟨accepted, tail, ?_⟩, by dsimp only; omega⟩
      refine ⟨hrest, hp.clauses, ?_, ?_, hp.attempts, hp.clausesBound, by dsimp only; omega, ?_, ?_, hp.reads⟩
      · dsimp only
        rw [hcells]
        omega
      · rw [hcells]
        exact hcap
      · simpa only [List.flatMap_cons, leaves, List.nil_append] using hsource
      · simp only [treeNodes] at hnodes
        dsimp only
        omega
    | Or left right =>
      obtain ⟨l, r, he, hleft, hright⟩ : ∃ l r,
          current = .or l r ∧ ExprAt nm names arena left l ∧ ExprAt nm names arena right r := by
        cases hcurrent with
        | or hl hr => exact ⟨_, _, rfl, hl, hr⟩
      subst current
      have hsize : rest.cells.val.length ≤ limits.nodes.val := by rw [hcells]; exact hcap
      step with Usize.sub_spec (x := limits.nodes) (y := rest.cells.len) (by scalar_tac) as ⟨spare, hspare⟩
      rw [Vec.len_val, hcells] at hspare
      have hreserved : spare.val + cells.val.length = limits.nodes.val := by
        rw [hspare]
        exact Nat.sub_add_cancel hcap
      split
      · have hshort : spare.val < 2 := by scalar_tac
        have htail := length_le_nodes tail
        have hL := treeNodes_pos l
        have hR := treeNodes_pos r
        simp only [treeNodes] at hnodes
        rw [WP.spec_ok]
        have hstop : limits.nodes.val < treeNodes q := calc
          limits.nodes.val = spare.val + cells.val.length := hreserved.symm
          _ < cells.val.length + 2 := by omega
          _ ≤ treeNodes q := by omega
        exact ⟨hp.reads, hwithin, hbefore, hp.clausesBound, by dsimp only; omega, hstop⟩
      · have hspace : 2 ≤ spare.val := by scalar_tac
        step with push_spec rest right hrest hright (by rw [hcells]; scalar_tac)
          as ⟨withRight, hrightTail, hrightLen⟩
        step with push_spec withRight left hrightTail hleft (by rw [hrightLen, hcells]; scalar_tac)
          as ⟨next, hnextStack, hnextLen⟩
        refine ⟨⟨accepted, l :: r :: tail, ?_⟩, by dsimp only; omega⟩
        refine ⟨hnextStack, hp.clauses, ?_, ?_, hp.attempts, hp.clausesBound, by dsimp only; omega, ?_, ?_, hp.reads⟩
        · rw [hnextLen, hrightLen, hcells]
          simp only [List.length_cons]
          omega
        · rw [hnextLen, hrightLen, hcells]
          calc
            _ ≤ spare.val + cells.val.length := by omega
            _ = limits.nodes.val := hreserved
        · simpa only [List.flatMap_cons, leaves, List.append_assoc] using hsource
        · simp only [List.map_cons, List.sum_cons, treeNodes] at hnodes ⊢
          omega
    | Span | Seq | And | Conv | Call =>
      obtain ⟨hleaf, hnode⟩ := leaf_at hcurrent (by intro h; cases h) (by intro _ _ h; cases h)
      exact leaf_step_spec definitions states symbols limits P q initial hP hnames hs hroom
        (_, arena, visited, attempted, cells, clauses) accepted tail current _ rest nextVisit hp
        hrest hcells hcurrent hleaf hnode hnext

private theorem loop_spec (definitions : Slice eval.Expr) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (limits : word_pair_union_source.Limits)
    (P : Program) (q : Rel) (initial : store.Store)
    (hP : ProgramAt nm names initial definitions P) (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hroom : Room initial (limits.clauses.val * WordPairSource.compileBudget states.val.length))
    (cursor : Cursor) (accepted pending : List Rel)
    (hPrefix : PrefixAt nm names P q initial limits (WordPairSource.compileBudget states.val.length)
      cursor accepted pending) :
    word_pair_union_source.try_report_loop cursor.1 cursor.2.1 definitions states symbols
      limits.nodes limits.clauses limits.rows limits.pairs cursor.2.2.1 cursor.2.2.2.1
      cursor.2.2.2.2.1 cursor.2.2.2.2.2 ⦃ result =>
        FinishedAt nm P q initial limits (WordPairSource.compileBudget states.val.length) result ⦄ := by
  unfold word_pair_union_source.try_report_loop
  apply loop.spec_decr_nat (fun (st : Cursor) => limits.nodes.val - st.2.2.1.val)
    (fun st => ∃ accepted pending,
      PrefixAt nm names P q initial limits (WordPairSource.compileBudget states.val.length) st accepted pending)
  · rintro ⟨top, current, visited, attempted, cells, clauses⟩ hentry
    refine WP.spec_mono (body_spec definitions states symbols limits P q initial hP hnames hs hroom
      (top, current, visited, attempted, cells, clauses) hentry) ?_
    intro result hresult
    cases result <;> exact hresult
  · exact ⟨accepted, pending, hPrefix⟩

/-- A source round makes at most one leaf compilation per admitted clause. -/
def compileBudget (clauseLimit stateCount : Nat) : Nat :=
  clauseLimit * WordPairSource.compileBudget stateCount

def OutcomeAt (nm : Option Nat → Sym) (P : Program) (q : Rel) (limits : word_pair_union_source.Limits)
    (work : word_pair_union_source.Work) : word_pair_union_source.Compilation → Prop
  | .Exact report => work.visited.val = treeNodes q ∧ work.attempted.val = (leaves q).length ∧
      UnionAt nm ((leaves q).map P.pairs) report ∧ den ((leaves q).map P.pairs) = P.pairs q
  | .Refused .TreeLimit => limits.nodes.val < treeNodes q
  | .Refused .ClauseLimit => work.attempted.val = limits.clauses.val
  | .Refused _ => 0 < work.attempted.val

structure Compiles (nm : Option Nat → Sym) (P : Program) (q : Rel) (arena out : store.Store)
    (limits : word_pair_union_source.Limits) (stateCount : Nat)
    (result : word_pair_union_source.Compilation) (work : word_pair_union_source.Work) : Prop where
  reads : Reads arena out (compileBudget work.attempted.val stateCount)
  visitCapacity : work.visited.val ≤ limits.nodes.val
  visitSource : work.visited.val ≤ treeNodes q
  attempts : work.attempted.val ≤ limits.clauses.val
  attemptVisits : work.attempted.val ≤ work.visited.val
  outcome : OutcomeAt nm P q limits work result

/-- Compile the complete source disjunction while preserving the source arena
and exposing administrative visits and actual attempts on every outcome. -/
theorem try_report_spec (arena : store.Store) (definitions : Slice eval.Expr) (query : eval.Expr)
    (states : Slice Usize) (symbols : word_plan.WordSymbols) (limits : word_pair_union_source.Limits)
    (P : Program) (q : Rel) (hi : Inv arena) (hP : ProgramAt nm names arena definitions P)
    (hq : ExprAt nm names arena query q) (hnames : Function.Injective names) (hs : SymbolsAt nm symbols)
    (hroom : Room arena (compileBudget limits.clauses.val states.val.length)) :
    word_pair_union_source.try_report arena definitions query states symbols limits ⦃ result out =>
      Compiles nm P q arena out limits states.val.length result.1 result.2 ⦄ := by
  unfold word_pair_union_source.try_report
  split
  · have hnodes : limits.nodes.val = 0 := by scalar_tac
    exact (WP.spec_ok _).mpr ⟨Reads.refl arena hi _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, by simpa only [OutcomeAt, hnodes] using treeNodes_pos q⟩
  · have hnodes : 1 ≤ limits.nodes.val := by scalar_tac
    let startStack : word_pair_union_source.Stack := ⟨Vec.new _, none⟩
    let startClauses : Vec word_pair_source.Report := Vec.new _
    have hstart : StackAt nm names arena startStack [] := .nil
    step with push_spec startStack query hstart hq (by simp [startStack]; scalar_tac)
      as ⟨stack, hstack, hstackLen⟩
    have hOne : stack.cells.val.length = 1 := by simpa [startStack] using hstackLen
    let cursor : Cursor := (stack.top, arena, 0#usize, 0#usize, stack.cells, startClauses)
    have hPrefix : PrefixAt nm names P q arena limits (WordPairSource.compileBudget states.val.length)
        cursor [] [q] := by
      refine ⟨hstack, .nil, ?_, ?_, rfl, Nat.zero_le _, Nat.zero_le _, ?_, ?_, Reads.refl arena hi _⟩
      · exact hOne.symm
      · exact hOne ▸ hnodes
      · simp
      · simp [cursor]
    step with loop_spec definitions states symbols limits P q arena hP hnames hs hroom cursor [] [q] hPrefix
      as ⟨now, visited, attempted, clauses, refusal, hf⟩
    cases refusal with
    | some reason =>
      rw [WP.spec_ok]
      refine ⟨hf.read, hf.visitedCapacity, hf.visitedSource, hf.attemptedCapacity, hf.attemptedVisits, ?_⟩
      cases reason <;> exact hf.stop
    | none =>
      have hx := hf.stop
      rcases hx with ⟨hvisits, hcount, hclauses⟩
      have hl := hclauses.length_eq
      rw [List.length_map, ← hcount] at hl
      dsimp only at hl
      have ha := hf.attemptedCapacity
      dsimp only at ha
      step with WordPairUnion.from_reports_spec clauses hclauses limits.clauses as ⟨built, hb⟩
      cases built with
      | ClauseLimit _ => exact False.elim (by have ht := hb.2; omega)
      | Exact report =>
        exact (WP.spec_ok _).mpr ⟨hf.read, hf.visitedCapacity, hf.visitedSource, hf.attemptedCapacity,
          hf.attemptedVisits, hvisits, hcount, hb.1, den_leaves P q⟩

end RwLogVerified.WordPairUnionSource
