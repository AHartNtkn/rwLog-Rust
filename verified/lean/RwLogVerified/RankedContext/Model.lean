import RwLogVerified.ContextIndex
import RwLog.Optimized.RankedContext.Scope

open Aeneas Aeneas.Std Result alloc.vec rwlog_core RwLog

namespace RwLogVerified.RankedContext

open RwLog.Optimized.RankedContext (Frame ground plug)
open RwLog.Optimized.TermView (ScopedTerm)
open ContextIndex (WordAt)

-- Labels name a native frame row. Ground constructor symbols are separate.
def label (row : Nat) : Sym :=
  String.ofList (List.replicate row 'r')

theorem label_injective : Function.Injective label := by
  intro a b h
  have he := congrArg (fun s : String => s.toList.length) h
  simpa [label] using he

def groundRow (names : Nat → Sym) (prior : List GTerm) :
    ranked_context.GroundNode → Option GTerm
  | .Atom atom => some (.sym (names atom.val))
  | .App left right => do
    let l ← prior[left.val]?
    let r ← prior[right.val]?
    some (.app l r)

def GroundChecked (nodes : List ranked_context.GroundNode) : Prop :=
  ∀ i (l r : Usize), nodes[i]? = some (.App l r) → l.val < i ∧ r.val < i

structure GroundAt (names : Nat → Sym) (nodes : List ranked_context.GroundNode)
    (terms : List GTerm) : Prop where
  size : nodes.length = terms.length
  row : ∀ i raw, nodes[i]? = some raw → ∃ term, terms[i]? = some term ∧
    groundRow names (terms.take i) raw = some term

inductive RuleAt (groundCount i : Nat) : ranked_context.Rule → context_grammar.Rule → Prop
  | hole : RuleAt groundCount i .Hole .Hole
  | join (left right : Usize) : RuleAt groundCount i (.Join left right) (.Join left right)
  | keepLeft (sibling : Usize) (label : U32) (codes : Vec U32)
      (hSibling : sibling.val < groundCount) (hLabel : label.val = i) (hCodes : codes.val = [label]) :
      RuleAt groundCount i (.KeepLeft sibling) (.Literal 0#u64 codes)
  | keepRight (sibling : Usize) (label : U32) (codes : Vec U32)
      (hSibling : sibling.val < groundCount) (hLabel : label.val = i) (hCodes : codes.val = [label]) :
      RuleAt groundCount i (.KeepRight sibling) (.Literal 0#u64 codes)

structure Lowered (groundCount : Nat) (raw : List ranked_context.Rule)
    (encoded : List context_grammar.Rule) : Prop where
  size : raw.length = encoded.length
  row : ∀ i r code, raw[i]? = some r → encoded[i]? = some code → RuleAt groundCount i r code

inductive FrameOf (groundTerms : List GTerm) : ranked_context.Rule → Frame → Prop
  | keepLeft (sibling : Usize) (term : GTerm) (h : groundTerms[sibling.val]? = some term) :
      FrameOf groundTerms (.KeepLeft sibling) (.keepLeft term)
  | keepRight (sibling : Usize) (term : GTerm) (h : groundTerms[sibling.val]? = some term) :
      FrameOf groundTerms (.KeepRight sibling) (.keepRight term)

def FrameAt (groundTerms : List GTerm) (raw : List ranked_context.Rule)
    (symbol : Sym) (frame : Frame) : Prop :=
  ∃ i rule, symbol = label i ∧ raw[i]? = some rule ∧ FrameOf groundTerms rule frame

abbrev FramesAt (groundTerms : List GTerm) (raw : List ranked_context.Rule) :=
  List.Forall₂ (FrameAt groundTerms raw)

structure At (names : Nat → Sym) (index : ranked_context.Index)
    (groundTerms : List GTerm) (labels : List (List Sym)) : Prop where
  ground : GroundAt names index.ground.val groundTerms
  paths : ContextIndex.At label index.paths labels
  frames : ∀ (i : Nat) (word : List Sym), labels[i]? = some word →
    ∃ frames, FramesAt groundTerms index.rules.val word frames
  rows : index.rules.val.length = labels.length

theorem At.frames_window {names : Nat → Sym} {index : ranked_context.Index}
    {terms : List GTerm} {labels : List (List Sym)} (h : At names index terms labels)
    {path : ContextIndex.Segment} {word : List Sym} (hw : WordAt labels path = some word) :
    ∃ frames, FramesAt terms index.rules.val word frames := by
  obtain ⟨whole, hWhole, _, hWord⟩ := ContextIndex.wordAt_parts hw
  obtain ⟨frames, hFrames⟩ := h.frames path.root.val whole hWhole
  rw [hWord]
  exact ⟨_, List.forall₂_take _ (List.forall₂_drop _ hFrames)⟩

def scopedVar (var : term_view.ScopedVar) : RwLog.Optimized.TermView.ScopedVar :=
  ⟨var.scope.val, var.slot.val⟩

def TailAt (terms : List GTerm) (tail : ranked_context.Tail) (term : ScopedTerm) : Prop :=
  match tail with
  | .Ground id => ∃ t, terms[id.val]? = some t ∧ term = ground t
  | .Variable var => term = .var (scopedVar var)

def ViewAt (index : ranked_context.Index) (terms : List GTerm) (labels : List (List Sym))
    (view : ranked_context.View) (term : ScopedTerm) : Prop :=
  match view with
  | .Ground id => TailAt terms (.Ground id) term
  | .Context path tail => ∃ word frames t, WordAt labels path = some word ∧
    FramesAt terms index.rules.val word frames ∧ TailAt terms tail t ∧ term = plug frames t

def HeadAt (names : Nat → Sym) (index : ranked_context.Index)
    (terms : List GTerm) (labels : List (List Sym)) (term : ScopedTerm) (head : ranked_context.Head) : Prop :=
  match head with
  | .Atom a => term = .sym (names a.val)
  | .Variable v => term = .var (scopedVar v)
  | .App left right => ∃ l r, ViewAt index terms labels left l ∧ ViewAt index terms labels right r ∧
    term = .app l r

def groundReadout (names : Nat → Sym) (index : ranked_context.Index)
    (terms : List GTerm) (labels : List (List Sym)) (term : GTerm) :
    core.result.Result ranked_context.Head ranked_context.ReadError → Prop
  | .Ok head => HeadAt names index terms labels (ground term) head
  | .Err _ => False

def ContextReportAt (names : Nat → Sym) (index : ranked_context.Index)
    (terms : List GTerm) (labels : List (List Sym)) (view : ranked_context.View)
    (term : ScopedTerm) (allowance : Usize) (report : ranked_context.Read) : Prop :=
  report.visited.val ≤ allowance.val ∧
  match report.result with
  | .Ok head => HeadAt names index terms labels term head
  | .Err .InvalidView => False
  | .Err .VisitLimit => report.visited = allowance ∧
    ∃ path tail word, view = .Context path tail ∧ WordAt labels path = some word ∧
      word ≠ [] ∧ allowance.val ≤ path.root.val

end RwLogVerified.RankedContext
