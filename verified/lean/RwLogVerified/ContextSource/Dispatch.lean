import RwLogVerified.ContextSource.Model

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.ContextSource

open RwLog.Optimized.ContextSource (graph graph_meet_equal graph_meet_different)
open ContextCompare (Cut StateAt)
open ContextIndex (At WordAt)

abbrev hole : context_grammar.Leaf :=
  .Variable { scope := 0#usize, slot := 0#u32 }

def JobAt (nm : Option Nat → Sym) (P : Program) (query : Rel) (job : context_source.Continuation) : Prop :=
  ∃ words left right l r,
    StateAt (symbols nm) words job.comparison l r ∧ WordAt words job.result.path = some left ∧
    job.result.leaf = hole ∧ Cut left right l r ∧
    P.pairs query = graph left ∩ graph right

def GraphAt (nm : Option Nat → Sym) (P : Program) (query : Rel) (native : context_source.Graph) : Prop :=
  ∃ words word, At (symbols nm) native.index words ∧ WordAt words native.view.path = some word ∧
    native.view.leaf = hole ∧ P.pairs query = graph word

def OutcomeAt (nm : Option Nat → Sym) (P : Program) (query : Rel) : context_source.Outcome → Prop
  | .Refused _ => True
  | .Pending job => JobAt nm P query job
  | .Empty => P.pairs query = ∅
  | .Graph native => GraphAt nm P query native

structure ReportAt (nm : Option Nat → Sym) (P : Program) (query : Rel) (allowance : Usize)
    (report : context_source.Report) : Prop where
  outcome : OutcomeAt nm P query report.outcome
  steps : report.steps.val ≤ allowance.val
  pause : ∀ job, report.outcome = .Pending job → report.steps = allowance

private theorem span_ready {words : List (List Sym)} {root : Usize} {word : List Sym}
    {out : core.result.Result ContextIndex.View context_index.NavigationError}
    (hw : words[root.val]? = some word) (h : ContextIndex.SpanAt words root hole out) :
    ∃ view, out = .Ok view ∧ view.leaf = hole ∧ WordAt words view.path = some word := by
  cases out with
  | Ok view =>
    obtain ⟨_, _, hLeaf, actual, hActual, hView⟩ := h
    have he := Option.some.inj (hActual.symm.trans hw)
    subst actual
    exact ⟨view, rfl, hLeaf, hView⟩
  | Err error =>
    cases error with
    | InvalidView =>
      change words[root.val]? = none at h
      rw [hw] at h
      contradiction
    | OutsideView | VisitLimit => exact False.elim h

theorem open_spec (nm : Option Nat → Sym) (hNames : Function.Injective nm)
    (P : Program) (query : Rel) (index : context_index.Index)
    (words : List (List Sym)) (left right : Usize) (l r : List Sym)
    (hIndex : At (symbols nm) index words) (hl : words[left.val]? = some l) (hr : words[right.val]? = some r)
    (hQuery : P.pairs query = graph l ∩ graph r) :
    context_source.open index left right ⦃ out => OutcomeAt nm P query out ⦄ := by
  unfold context_source.open
  step with ContextIndex.span_spec (symbols nm) index words left hole hIndex as ⟨a, ha⟩
  obtain ⟨a, rfl, hLeafA, hViewA⟩ := span_ready hl ha
  dsimp only
  step with ContextIndex.span_spec (symbols nm) index words right hole hIndex as ⟨b, hb⟩
  obtain ⟨b, rfl, hLeafB, hViewB⟩ := span_ready hr hb
  dsimp only
  step with ContextCompare.start_spec (symbols nm) (symbols_injective hNames) index words a b hIndex as ⟨opening, hOpen⟩
  cases opening with
  | Ready state =>
    obtain ⟨_, ha, hb, x, y, hState⟩ := hOpen
    have hX := hState.leftWord
    have hY := hState.rightWord
    rw [ha, hViewA] at hX
    rw [hb, hViewB] at hY
    have heX := Option.some.inj hX
    have heY := Option.some.inj hY
    subst x
    subst y
    dsimp only
    rw [WP.spec_ok]
    exact ⟨words, l, r, l, r, hState, hViewA, hLeafA, Cut.refl l r, hQuery⟩
  | Different returned =>
    have hDifferent : l ≠ r := by
      intro he
      apply hOpen.2
      simp [ContextIndex.denote, hViewA, hViewB, hLeafA, hLeafB, he]
    dsimp only
    rw [WP.spec_ok]
    exact hQuery.trans (graph_meet_different hDifferent)
  | InvalidView returned =>
    obtain ⟨_, hInvalid⟩ := hOpen
    rcases hInvalid with h | h
    · rw [hViewA] at h
      contradiction
    · rw [hViewB] at h
      contradiction

theorem advance_spec (nm : Option Nat → Sym) (hNames : Function.Injective nm)
    (P : Program) (query : Rel) (job : context_source.Continuation) (allowance : Usize)
    (hJob : JobAt nm P query job) :
    context_source.advance job allowance ⦃ out => ReportAt nm P query allowance out ⦄ := by
  obtain ⟨words, left, right, l, r, hState, hView, hLeaf, hCut, hQuery⟩ := hJob
  unfold context_source.advance
  step with ContextCompare.advance_spec (symbols nm) (symbols_injective hNames) words job.comparison
    l r allowance hState as ⟨compared, hComparison⟩
  have hOut := hComparison.outcome
  cases hDecision : compared.decision with
  | Pending next =>
    rw [hDecision] at hOut
    obtain ⟨_, _, _, x, y, hState', hCut'⟩ := hOut
    rw [WP.spec_ok]
    exact ⟨⟨words, left, right, x, y, hState', hView, hLeaf, hCut.trans hCut', hQuery⟩,
      hComparison.steps, fun _ _ => hComparison.exhausted next hDecision⟩
  | Equal index =>
    rw [hDecision] at hOut
    obtain ⟨hIndex, he⟩ := hOut
    have heq := hCut.eq_iff.mpr he
    have hGraph : P.pairs query = graph left := by
      rw [hQuery, ← heq, graph_meet_equal]
    rw [WP.spec_ok]
    exact ⟨⟨words, left, hIndex.symm ▸ hState.table, hView, hLeaf, hGraph⟩, hComparison.steps, by simp⟩
  | Different index =>
    rw [hDecision] at hOut
    obtain ⟨_, he⟩ := hOut
    have hDifferent : left ≠ right := fun heq => he (hCut.eq_iff.mp heq)
    rw [WP.spec_ok]
    exact ⟨hQuery.trans (graph_meet_different hDifferent), hComparison.steps, by simp⟩
  | InvalidState index =>
    rw [hDecision] at hOut
    exact False.elim hOut

end RwLogVerified.ContextSource
