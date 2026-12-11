import RwLogVerified.ContextIndex
import RwLogVerified.ContextMatch

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.ContextPrefix

open RwLog.Optimized.TermView (ScopedVar ScopedTerm)
open RwLog.Optimized.ContextGrammar (Leaf plug plug_append)
open RwLogVerified.ContextGrammar (Symbols decodeLeaf)
open RwLogVerified.ContextMatch (decodeVar)
open ContextIndex (View WordAt denote)

def spelled (names : Symbols) (prefixSymbols : Slice U32) : List Sym :=
  prefixSymbols.val.map (fun symbol => names symbol.val)

def Agrees (front target : List Sym) (count : Nat) : Prop :=
  ∀ i, i < count → front[i]? = target[i]?

theorem Agrees.zero (front target : List Sym) : Agrees front target 0 :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem Agrees.succ {front target : List Sym} {count : Nat} (h : Agrees front target count)
    (hnext : front[count]? = target[count]?) : Agrees front target (count + 1) := by
  intro i hi
  by_cases he : i = count
  · subst i
    exact hnext
  · exact h i (by omega)

theorem Agrees.take {front target : List Sym} (h : Agrees front target front.length)
    (hlen : front.length ≤ target.length) : target.take front.length = front := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hlen]
  · intro i hi hj
    have ht : i < target.length := hj.trans_le hlen
    have he := h i hj
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem ht] at he
    simpa only [List.getElem_take] using (Option.some.inj he).symm

def pattern (names : Symbols) (prefixSymbols : Slice U32) (hole : term_view.ScopedVar) : ScopedTerm :=
  plug (spelled names prefixSymbols) (.var (decodeVar hole))

private theorem plug_bind (front : List Sym) (tail : ScopedTerm) (σ : ScopedVar → ScopedTerm) :
    (plug front tail).bind σ = plug front (tail.bind σ) := by
  induction front with
  | nil => rfl
  | cons symbol front ih =>
    change (Term.app (.sym symbol) (plug front tail)).bind σ =
      Term.app (.sym symbol) (plug front (tail.bind σ))
    rw [Term.bind, ih]
    rfl

theorem bind_pattern (names : Symbols) (prefixSymbols : Slice U32) (hole : term_view.ScopedVar)
    (σ : ScopedVar → ScopedTerm) :
    (pattern names prefixSymbols hole).bind σ = plug (spelled names prefixSymbols) (σ (decodeVar hole)) := by
  rw [pattern, plug_bind]
  rfl

/-- Every scoped hole value is characterized by the exact prefix and suffix
of the target. This theorem concerns the source term, not the physical view. -/
theorem plug_instance_iff (front target : List Sym) (leaf : Leaf) (replacement : ScopedTerm) :
    plug front replacement = plug target leaf.denote ↔
      front.length ≤ target.length ∧ target.take front.length = front ∧
        replacement = plug (target.drop front.length) leaf.denote := by
  induction front generalizing target with
  | nil => simp [plug]
  | cons symbol front ih =>
    cases target with
    | nil => cases leaf <;> simp [plug, Leaf.denote]
    | cons other rest =>
      change Term.app (.sym symbol) (plug front replacement) = Term.app (.sym other) (plug rest leaf.denote) ↔ _
      simp only [Term.app.injEq, Term.sym.injEq, ih, List.length_cons, Nat.add_le_add_iff_right,
        List.take_succ_cons, List.drop_succ_cons, List.cons.injEq]
      constructor
      · rintro ⟨hname, hlen, hfront, htail⟩
        exact ⟨hlen, ⟨hname.symm, hfront⟩, htail⟩
      · rintro ⟨hlen, ⟨hname, hfront⟩, htail⟩
        exact ⟨hname.symm, hlen, hfront, htail⟩

private theorem plug_vars (front : List Sym) (tail : ScopedTerm) : (plug front tail).vars = tail.vars := by
  induction front with
  | nil => rfl
  | cons symbol front ih =>
    change (Term.app (.sym symbol) (plug front tail)).vars = _
    simpa [Term.vars] using ih

theorem suffix_fresh (word : List Sym) (leaf : Leaf) (hole : ScopedVar)
    (h : leaf ≠ .variable hole) : hole ∉ (plug word leaf.denote).vars := by
  rw [plug_vars]
  cases leaf with
  | atom symbol => simp [Leaf.denote, Term.vars]
  | «variable» rigid => simpa [Leaf.denote, Term.vars, eq_comm] using h

def attempted (status : context_prefix.Comparison) (compared : Nat) : Nat :=
  match status with
  | .VisitLimit => compared + 1
  | _ => compared

def ScanResult (front word : List Sym) (scan : context_prefix.Scan) : Prop :=
  match scan.status with
  | .Same => scan.compared.val = front.length ∧ Agrees front word front.length
  | .Different => ∃ i, scan.compared.val = i + 1 ∧ Agrees front word i ∧ front[i]? ≠ word[i]?
  | .VisitLimit => scan.remaining.val = 0 ∧ scan.compared.val < front.length ∧ Agrees front word scan.compared.val
  | .InvalidView => False

structure Scanned (front word : List Sym) (root budget : Usize) (scan : context_prefix.Scan) : Prop where
  room : scan.remaining.val ≤ budget.val
  compared : scan.compared.val ≤ front.length
  visits : budget.val - scan.remaining.val ≤ attempted scan.status scan.compared.val * (root.val + 1)
  result : ScanResult front word scan

def Rigid (names : Symbols) (hole : term_view.ScopedVar) (target : View) : Prop :=
  decodeLeaf names target.leaf ≠ .variable (decodeVar hole)

def Decision (names : Symbols) (words : List (List Sym)) (prefixSymbols : Slice U32)
    (hole : term_view.ScopedVar) (target : View) (comparisonLimit visitLimit : Usize)
    (report : context_prefix.Report) : Prop :=
  match report.outcome with
  | .Unsupported => ¬Rigid names hole target ∧ report.compared.val = 0 ∧ report.visited.val = 0
  | .InvalidView => WordAt words target.path = none ∧ report.compared.val = 0 ∧ report.visited.val = 0
  | .ComparisonLimit => ∃ word, WordAt words target.path = some word ∧
      prefixSymbols.val.length ≤ word.length ∧ comparisonLimit.val < prefixSymbols.val.length ∧
      report.compared.val = 0 ∧ report.visited.val = 0
  | .VisitLimit => ∃ word, WordAt words target.path = some word ∧
      prefixSymbols.val.length ≤ word.length ∧ prefixSymbols.val.length ≤ comparisonLimit.val ∧
      report.compared.val < prefixSymbols.val.length ∧ report.visited.val = visitLimit.val ∧
      Agrees (spelled names prefixSymbols) word report.compared.val
  | .NoMatch => ∃ word, WordAt words target.path = some word ∧
      ∀ σ, (pattern names prefixSymbols hole).bind σ ≠ plug word (decodeLeaf names target.leaf).denote
  | .Bound binding => ∃ word residual, WordAt words target.path = some word ∧
      denote names words binding.value = some residual ∧ binding.variable = hole ∧
      binding.value.path.root = target.path.root ∧ binding.value.leaf = target.leaf ∧
      report.compared.val = prefixSymbols.val.length ∧ decodeVar hole ∉ residual.vars ∧
      ∀ σ, (pattern names prefixSymbols hole).bind σ = plug word (decodeLeaf names target.leaf).denote ↔
        σ (decodeVar hole) = residual

structure ReportAt (names : Symbols) (words : List (List Sym)) (prefixSymbols : Slice U32)
    (hole : term_view.ScopedVar) (target : View) (comparisonLimit visitLimit : Usize)
    (report : context_prefix.Report) : Prop where
  comparisons : report.compared.val ≤ min prefixSymbols.val.length comparisonLimit.val
  visits : report.visited.val ≤ visitLimit.val
  structural : report.visited.val ≤ (report.compared.val +
    (match report.outcome with | .VisitLimit => 1 | _ => 0)) * (target.path.root.val + 1)
  decision : Decision names words prefixSymbols hole target comparisonLimit visitLimit report

end RwLogVerified.ContextPrefix
