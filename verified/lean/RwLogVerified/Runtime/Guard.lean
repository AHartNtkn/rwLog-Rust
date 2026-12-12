import RwlogSorts.Funs
import RwLogVerified.RuntimeValidation
import RwLogVerified.Runtime.Term.Ground
import RwLogVerified.Runtime.Term.Model
import RwLogVerified.ArenaCanonical
import Mathlib.Order.Prod.Lex.Basic

/-!
# Native constraint decisions

The surface classifier uses the shape supplied by the arena and the checked
sort columns. Successful ground observations are independent of valuations.
An open observation carries no rejection or simplification claim.
-/

open Aeneas Aeneas.Std Result ControlFlow RwLog
open rwlog_sorts RwLogVerified.Runtime.Sorts

namespace RwLogVerified.Runtime.Guard

open RuntimeValidation

/-- A head scan can start a ground check. Ground checks consume frames
until they finish. -/
def remainingWork {Host Scan : Type} (scanWork : Scan → Nat) (groundWork : Host → Nat)
    (phase : guard.GuardPhase Scan) (host : Host) : Nat ×ₗ Nat :=
  match phase with
  | .Head scan => toLex (2, scanWork scan)
  | .Ground _ => toLex (1, groundWork host)
  | .Ready _ => toLex (0, 0)

private theorem classify_total (head : guard.GuardHeadObservation) :
    guard.classify head ⦃ _ => True ⦄ := by
  cases head with
  | Unary column argument => cases column <;> simp [guard.classify, WP.spec_ok]
  | Binary different left right =>
    cases different
    · exact (WP.spec_ok _).mpr trivial
    · simp only [guard.classify, ↓reduceIte]
      split <;> exact (WP.spec_ok _).mpr trivial
  | _ => simp [guard.classify, WP.spec_ok]

theorem step_work_decreases {Host Scan Error : Type} (copy : core.marker.Copy Scan)
    (host : guard.GuardWork Host Scan Error) (scanWork : Scan → Nat) (groundWork : Host → Nat)
    (state : Host) (phase : guard.GuardPhase Scan)
    (inspect : ∀ scan, phase = .Head scan →
      host.inspect state scan ⦃ out =>
        match out with
        | .Ok (.Pending next) => scanWork next < scanWork scan
        | _ => True ⦄)
    (seed : ∀ check, host.seed state check ⦃ _ => True ⦄)
    (ground : ∀ check, phase = .Ground check →
      host.ground state check ⦃ (out, after) =>
        out = .Ok none → groundWork after < groundWork state ⦄) :
    guard.step copy host phase state ⦃ (result, next, after) =>
      match result with
      | .Err _ => next = phase
      | .Ok _ => (∃ verdict, phase = .Ready verdict ∧ next = phase) ∨
          remainingWork scanWork groundWork next after < remainingWork scanWork groundWork phase state ⦄ := by
  cases phase with
  | Head scan =>
    unfold guard.step
    refine WP.spec_bind (inspect scan rfl) ?_
    intro event observed
    cases event with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok event =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases event with
      | Pending next =>
        exact (WP.spec_ok _).mpr (.inr (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, observed⟩)))
      | Observed head =>
        refine WP.spec_bind (classify_total head) ?_
        intro route _
        cases route with
        | Residual | Refuted =>
          simp [WP.spec_ok, remainingWork, Prod.Lex.lt_iff]
        | «Sort» column argument | Different column argument =>
          refine WP.spec_bind (seed _) ?_
          rintro ⟨result, after⟩ _
          cases result with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
          | Ok _ =>
            simp [WP.spec_ok, remainingWork, Prod.Lex.lt_iff]
  | Ground check =>
    unfold guard.step
    refine WP.spec_bind (ground check rfl) ?_
    rintro ⟨event, after⟩ progressed
    cases event with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    | Ok outcome =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      cases outcome with
      | none =>
        simp [WP.spec_ok, remainingWork, Prod.Lex.lt_iff, progressed rfl]
      | some ready => simp [WP.spec_ok, remainingWork, Prod.Lex.lt_iff]
  | Ready ready => exact (WP.spec_ok _).mpr (.inl ⟨ready, rfl, rfl⟩)

/-- Evidence for the root inspection before the native classifier is called. -/
inductive HeadAt (source : Sorts) (termAt : Usize → Pat) (nameAt : Usize → Name) :
    guard.GuardHeadObservation → Pat → Prop where
  | openHead (p : Pat) : HeadAt source termAt nameAt .Open p
  | atom (symbol : Sym) : HeadAt source termAt nameAt .Atom (.sym symbol)
  | unary (column argument : Usize) :
      HeadAt source termAt nameAt (.Unary (some column) argument)
        (.app (.sym (nameAt column)) (termAt argument))
  | missing {key : Name} (absent : source.lookup key = none) (argument : Usize) :
      HeadAt source termAt nameAt (.Unary none argument) (.app (.sym key) (termAt argument))
  | empty {key : Name} (noMembers : ∀ t, ¬ source.Mem key t) (argument : Usize) :
      HeadAt source termAt nameAt (.EmptyUnary argument) (.app (.sym key) (termAt argument))
  | binary {symbol : Sym} {isDisequality : Bool} (left right : Usize)
      (truth : isDisequality = true ↔ symbol = neSym) :
      HeadAt source termAt nameAt (.Binary isDisequality left right)
        (.app (.app (.sym symbol) (termAt left)) (termAt right))
  | overApplied (head left right last : Pat) :
      HeadAt source termAt nameAt .OverApplied (.app (.app (.app head left) right) last)

/-- What the returned native route authorizes the publication code to do. -/
inductive RouteAt (source : Sorts) (termAt : Usize → Pat) (nameAt : Usize → Name) :
    guard.GuardRouteDecision → Pat → Prop where
  | residual (p : Pat) : RouteAt source termAt nameAt .Residual p
  | refuted {p : Pat} (reject : ∀ subst : Nat → GTerm, ¬ source.Holds (p.bind subst)) :
      RouteAt source termAt nameAt .Refuted p
  | sort (column argument : Usize) :
      RouteAt source termAt nameAt (.«Sort» column argument)
        (.app (.sym (nameAt column)) (termAt argument))
  | different {left right : Usize} (distinct : left ≠ right) :
      RouteAt source termAt nameAt (.Different left right)
        (.app (.app (.sym neSym) (termAt left)) (termAt right))

theorem classify_spec {source : Sorts} {termAt : Usize → Pat} {nameAt : Usize → Name}
    {head : guard.GuardHeadObservation} {constraint : Pat} (observed : HeadAt source termAt nameAt head constraint) :
    guard.classify head ⦃ route => RouteAt source termAt nameAt route constraint ⦄ := by
  cases observed with
  | openHead => exact (WP.spec_ok _).mpr (.residual _)
  | atom symbol => exact (WP.spec_ok _).mpr (.refuted (impossible_rigid_atom source symbol))
  | unary column argument => exact (WP.spec_ok _).mpr (.sort column argument)
  | missing absent argument =>
    exact (WP.spec_ok _).mpr (.refuted (impossible_undeclared source absent (termAt argument)))
  | empty noMembers argument =>
    exact (WP.spec_ok _).mpr (.refuted fun subst => noMembers ((termAt argument).bind subst))
  | overApplied head left right last =>
    exact (WP.spec_ok _).mpr (.refuted (impossible_extra_argument source head left right last))
  | @binary symbol isDisequality left right truth =>
    cases isDisequality with
    | false =>
      have wrong : symbol ≠ neSym := fun yes => Bool.noConfusion (truth.mpr yes)
      exact (WP.spec_ok _).mpr (.refuted (impossible_wrong_binary_head source wrong
        (termAt left) (termAt right)))
    | true =>
      obtain rfl : symbol = neSym := truth.mp rfl
      by_cases distinct : left = right
      · subst right
        have result : guard.classify (.Binary true left left) = .ok .Refuted := by
          simp [guard.classify]
        rw [result]
        exact (WP.spec_ok _).mpr (.refuted (impossible_equal_disequality source (termAt left)))
      · have different : (left != right) = true := bne_iff_ne.mpr distinct
        have result : guard.classify (.Binary true left right) = .ok (.Different left right) := by
          simp [guard.classify, different]
        rw [result]
        exact (WP.spec_ok _).mpr (.different distinct)

/-- A native early rejection discards only a source-empty symbolic row. -/
theorem classify_refuted_spec {source : Sorts} {termAt : Usize → Pat} {nameAt : Usize → Name}
    {head : guard.GuardHeadObservation} {constraint : Pat} (observed : HeadAt source termAt nameAt head constraint)
    (span : Span) (present : constraint ∈ span.c) :
    guard.classify head ⦃ route => route = .Refuted → span.denAt source.interp = ∅ ⦄ := by
  refine WP.spec_mono (classify_spec observed) ?_
  rintro route exactRoute rfl
  cases exactRoute with
  | refuted reject => exact drop_refuted source span present reject

/-- The row-major application transition used by the live constraint job is
the transition of the checked source automaton. -/
theorem application_spec (machine : TreeAutomataNative.Machine) (valid : TreeAutomataNative.Valid machine)
    (left right : Usize) (hl : left.val < machine.accepting.val.length)
    (hr : right.val < machine.accepting.val.length) :
    guard.ground_application machine.application machine.accepting.len left right ⦃ out =>
      out.val = (TreeAutomataNative.applicationAt machine valid ⟨left.val, hl⟩ ⟨right.val, hr⟩).val ⦄ := by
  exact TreeAutomataNative.application_state_spec machine valid left right hl hr

/-- A definite Boolean observation agrees with every instantiation of a guard. -/
def Exact (source : Sorts) (constraint : Pat) (verdict : Bool) : Prop :=
  ∀ subst : Nat → GTerm, source.Holds (constraint.bind subst) ↔ verdict = true

private theorem ground_bind (ground : GTerm) (subst : Nat → GTerm) :
    (ground.rename (Empty.elim : Empty → Nat)).bind subst = ground := by
  induction ground with
  | var impossible => nomatch impossible
  | sym _ => rfl
  | app left right ihLeft ihRight =>
    change Term.app ((left.rename (Empty.elim : Empty → Nat)).bind subst)
      ((right.rename (Empty.elim : Empty → Nat)).bind subst) = .app left right
    rw [ihLeft, ihRight]

/-- The table's retained state indices may be read by the constraint job. -/
def Reads (source : Sorts) (key : Name) (column : Slice Bool) (stateOf : GTerm → Nat) : Prop :=
  ∀ term, column.val[stateOf term]? = some true ↔ source.Mem key term

open SortMutualAutomata (Candidate Decl Column Admits ColumnFlag)
open SortRegularAutomata (CommonColumn)

/-- The first declaration's member column reads the source sort exactly. -/
theorem checked_column_spec {nm : Option Nat → Sym} (hnm : Function.Injective nm) (sorts : Slice Decl)
    (anchor key : U32) (candidate : Candidate) (common : Slice CommonColumn)
    (limits : rwlog_sorts.sort_regular_automata.Limits) (source : Sorts)
    (faithful : SortDecision.SortsAt nm sorts source) (position : Usize) (column : Column)
    (first : SortAutomataNative.FirstAt sorts.val (fun row => row.name = key) position)
    (selected : candidate.columns.val[position.val]? = some column) :
    rwlog_sorts.sort_regular_automata.check sorts anchor candidate common limits ⦃ result =>
      match result with
      | .Ok machine => ∃ valid : TreeAutomataNative.Valid machine,
          Reads source (SortDecision.symbol nm key) column.member.deref
            (fun term => ((TreeAutomataNative.model nm machine valid).run term).val)
      | .Err _ => True ⦄ := by
  refine WP.spec_mono (check_all_sort_guards_spec hnm sorts anchor candidate common limits source faithful) ?_
  intro result observed
  cases result with
  | Err _ => trivial
  | Ok machine =>
    obtain ⟨valid, exactColumns⟩ := observed
    refine ⟨valid, fun term => ?_⟩
    let state := ((TreeAutomataNative.model nm machine valid).run term).val
    change column.member.deref.val[state]? = some true ↔
      source.Holds (.app (.sym (SortDecision.symbol nm key)) term)
    have memberValue : column.member.deref.val = column.member.val := by simp [alloc.vec.Vec.deref]
    rw [memberValue]
    have flag : ColumnFlag candidate.columns.val position.val state ↔ column.member.val[state]? = some true := by
      unfold ColumnFlag
      simp [selected]
    exact flag.symm.trans ((SortMutualAutomata.admittance_at first).symm.trans (exactColumns key term))

theorem ground_sort_spec (source : Sorts) (key : Name) (argument : GTerm) (column : Slice Bool)
    (state : Usize) (index : state.val < column.val.length)
    (reads : column.val[state.val] = true ↔ source.Mem key argument) :
    guard.ground_sort column state ⦃ verdict =>
      Exact source (.app (.sym key) (argument.rename Empty.elim)) verdict ⦄ := by
  unfold guard.ground_sort
  step with Slice.index_usize_spec column state index as ⟨out, hbit⟩
  intro subst
  change source.Mem key ((argument.rename (Empty.elim : Empty → Nat)).bind subst) ↔ out = true
  rw [ground_bind, hbit]
  exact reads.symm

theorem ground_sort_reads_spec (source : Sorts) (key : Name) (argument : GTerm) (column : Slice Bool)
    (stateOf : GTerm → Nat) (reads : Reads source key column stateOf) (state : Usize)
    (runArgument : state.val = stateOf argument) (index : state.val < column.val.length) :
    guard.ground_sort column state ⦃ verdict =>
      Exact source (.app (.sym key) (argument.rename Empty.elim)) verdict ⦄ := by
  apply ground_sort_spec source key argument column state index
  have readArgument := reads argument
  rw [← runArgument, List.getElem?_eq_getElem index, Option.some.injEq] at readArgument
  exact readArgument

/-- A state read from the shared ground cache decides the source guard
on the original arena term, using the prepared declaration's membership column. -/
theorem cached_ground_sort_spec (source : Sorts) (key : Name) (column : Slice Bool)
    (symbol : Nat → Sym) (width : Nat) (nodes : Slice Runtime.Term.Node)
    (atom : Usize → Option Usize) (join : Usize → Usize → Usize)
    (run : GTerm → Usize) (id state : Usize) (argument : Pat)
    (decoded : Runtime.Term.TermAt nodes symbol width ⟨id, 0#usize⟩ argument)
    (cached : Runtime.Term.Ground.ValueAt nodes atom join id state)
    (older : ∀ id lhs rhs : Usize, nodes.val[id.val]? = some (.App lhs rhs) →
      lhs.val < id.val ∧ rhs.val < id.val)
    (runSym : ∀ code target, atom code = some target → run (.sym (symbol code.val)) = target)
    (runApp : ∀ lhs rhs, run (.app lhs rhs) = join (run lhs) (run rhs))
    (reads : Reads source key column (fun t => (run t).val))
    (inside : state.val < column.val.length) :
    guard.ground_sort column state ⦃ verdict => Exact source (.app (.sym key) argument) verdict ⦄ := by
  obtain ⟨ground, exactTerm, computed⟩ := cached.decoded symbol width older run runSym runApp
  rw [Runtime.Term.term_unique decoded exactTerm]
  exact ground_sort_reads_spec source key ground column _ reads state
    (congrArg UScalar.val computed.symm) inside

private def EmptyPrefix (column : Slice Bool) (count : Nat) : Prop :=
  ∀ state < count, column.val[state]? ≠ some true

private theorem column_empty_loop_spec (column : Slice Bool) (initial : Usize)
    (bound : initial.val ≤ column.val.length) (earlier : EmptyPrefix column initial.val) :
    guard.column_empty_loop column initial ⦃ answer =>
      answer = true ↔ EmptyPrefix column column.val.length ⦄ := by
  unfold guard.column_empty_loop
  apply loop.spec_decr_nat (fun index : Usize => column.val.length - index.val)
    (fun index => index.val ≤ column.val.length ∧ EmptyPrefix column index.val)
  · intro current ⟨currentBound, currentPrefix⟩
    unfold guard.column_empty_loop.body
    dsimp only
    split
    · have hidx : current.val < column.val.length := by scalar_tac
      step with Slice.index_usize_spec column current hidx as ⟨bit, hbit⟩
      split
      · rename_i accepted
        have nonempty : ¬ EmptyPrefix column column.val.length := by
          intro none
          apply none current.val hidx
          rw [List.getElem?_eq_getElem hidx, ← hbit, accepted]
        exact (WP.spec_ok _).mpr (by simp [nonempty])
      · rename_i rejected
        step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have increment : next.val = current.val + 1 := hnext
        refine ⟨by omega, ?_, by omega⟩
        intro tested included
        by_cases earlier : tested < current.val
        · exact currentPrefix tested earlier
        · have exactIndex : tested = current.val := by omega
          subst tested
          rw [List.getElem?_eq_getElem hidx, ← hbit]
          simpa using rejected
    · have atEnd : current.val = column.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using currentPrefix)
  · exact ⟨bound, earlier⟩

/-- The empty-column scan visits every accepting bit of the supplied table. -/
theorem column_empty_spec (column : Slice Bool) :
    guard.column_empty column ⦃ answer =>
      answer = true ↔ ∀ state < column.val.length, column.val[state]? ≠ some true ⦄ := by
  exact column_empty_loop_spec column 0#usize (by simp) (by simp [EmptyPrefix])

/-- Even without reachability of every listed state, a checked column with
no accepting bit rules out the sort for all source terms. -/
theorem column_empty_sound (source : Sorts) (key : Name) (column : Slice Bool)
    (stateOf : GTerm → Nat) (reads : Reads source key column stateOf) :
    guard.column_empty column ⦃ answer => answer = true → ∀ term, ¬ source.Mem key term ⦄ := by
  refine WP.spec_mono (column_empty_spec column) ?_
  intro answer exact answerEmpty term accepted
  have bit := (reads term).mpr accepted
  have bound := (List.getElem?_eq_some_iff.mp bit).1
  exact (exact.mp answerEmpty) (stateOf term) bound bit

/-- A column over reachable states decides emptiness in both directions. -/
theorem column_empty_exact (source : Sorts) (key : Name) (column : Slice Bool)
    (stateOf : GTerm → Nat) (reads : Reads source key column stateOf)
    (reachable : ∀ state < column.val.length, ∃ term, stateOf term = state) :
    guard.column_empty column ⦃ answer => answer = true ↔ ∀ term, ¬ source.Mem key term ⦄ := by
  refine WP.spec_mono (column_empty_spec column) ?_
  intro answer exact
  rw [exact]
  constructor
  · intro noBits term accepted
    have bit := (reads term).mpr accepted
    have bound := (List.getElem?_eq_some_iff.mp bit).1
    exact noBits _ bound bit
  · intro noMembers state bound bit
    obtain ⟨term, reached⟩ := reachable state bound
    apply noMembers term
    exact (reads term).mp (reached.symm ▸ bit)

theorem ground_different_spec (source : Sorts) (left right : Usize) (a b : GTerm)
    (interned : left = right ↔ a = b) :
    guard.ground_different left right ⦃ verdict =>
      Exact source (.app (.app (.sym neSym) (a.rename Empty.elim)) (b.rename Empty.elim)) verdict ⦄ := by
  unfold guard.ground_different
  apply (WP.spec_ok _).mpr
  intro subst
  change source.Holds (.app (.app (.sym neSym) ((a.rename (Empty.elim : Empty → Nat)).bind subst))
    ((b.rename (Empty.elim : Empty → Nat)).bind subst)) ↔ (left != right) = true
  rw [ground_bind, ground_bind, ground_disequality_exact, bne_iff_ne]
  exact not_congr interned.symm

/-- Finishing both root visits justifies the live handle comparison even
when the two operands share cached descendants or equal ground terms. -/
theorem cached_ground_different_spec (source : Sorts)
    (symbol : Nat → Sym) (width : Nat) (nodes : Slice Runtime.Term.Node)
    (canonical : Runtime.Term.CanonicalArena nodes symbol)
    (atom : Usize → Option Usize) (join : Usize → Usize → Usize)
    (run : GTerm → Usize) (left right leftState rightState : Usize) (lhs rhs : Pat)
    (leftAt : Runtime.Term.TermAt nodes symbol width ⟨left, 0#usize⟩ lhs)
    (rightAt : Runtime.Term.TermAt nodes symbol width ⟨right, 0#usize⟩ rhs)
    (leftCache : Runtime.Term.Ground.ValueAt nodes atom join left leftState)
    (rightCache : Runtime.Term.Ground.ValueAt nodes atom join right rightState)
    (older : ∀ id l r : Usize, nodes.val[id.val]? = some (.App l r) → l.val < id.val ∧ r.val < id.val)
    (runSym : ∀ code target, atom code = some target → run (.sym (symbol code.val)) = target)
    (runApp : ∀ l r, run (.app l r) = join (run l) (run r)) :
    guard.ground_different left right ⦃ verdict => Exact source (.app (.app (.sym neSym) lhs) rhs) verdict ⦄ := by
  obtain ⟨a, decodedLeft, _⟩ := leftCache.decoded symbol width older run runSym runApp
  obtain ⟨b, decodedRight, _⟩ := rightCache.decoded symbol width older run runSym runApp
  rw [Runtime.Term.term_unique leftAt decodedLeft, Runtime.Term.term_unique rightAt decodedRight]
  apply ground_different_spec source left right a b
  constructor
  · intro same
    subst right
    have terms := Runtime.Term.term_unique decodedLeft decodedRight
    simpa only [ground_bind] using congrArg (fun p : Pat => p.bind (fun _ => a)) terms
  · intro same
    subst b
    exact canonical.same_term_id (a := ⟨left, 0#usize⟩) (b := ⟨right, 0#usize⟩)
      rfl decodedLeft decodedRight

theorem drop_of_false {source : Sorts} {constraint : Pat} (span : Span) (present : constraint ∈ span.c)
    (decided : Exact source constraint false) : span.denAt source.interp = ∅ :=
  drop_refuted source span present (fun subst h => Bool.noConfusion ((decided subst).mp h))

theorem remove_of_true {source : Sorts} (span : Span) (keep : Pat → Bool)
    (decided : ∀ guard ∈ span.c, keep guard = false → Exact source guard true) :
    ({ span with c := span.c.filter keep } : Span).denAt source.interp = span.denAt source.interp :=
  remove_checked_true source span keep
    (fun guard present removed subst => (decided guard present removed subst).mpr rfl)

end RwLogVerified.Runtime.Guard
