import RwLog.Optimized.MsoTree.CompileLogic
import RwLog.Optimized.MsoTree.MarkedPaths

/-! Valid first-order markings give the same atomic tests as node addresses. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

def marksFor {nodes sets : Nat} (values : Fin nodes → List Nat) (masks : Fin sets → List Nat → Bool) (path : List Nat) :
    Marks nodes sets where
  node i := decide (path = values i)
  set i := masks i path

def AnnotatedAt {Symbol : Type} {arity : Symbol → Nat} {nodes sets : Nat}
    (plain : Tree arity) (marked : Tree (markedArity arity nodes sets))
    (values : Fin nodes → List Nat) (masks : Fin sets → List Nat → Bool) : Prop :=
  ∀ path, marked.atAddress path = (plain.atAddress path).map (fun label => (label, marksFor values masks path))

section

variable {Symbol : Type} {arity : Symbol → Nat} {nodes sets : Nat}
variable {plain : Tree arity} {marked : Tree (markedArity arity nodes sets)}
variable {values : Fin nodes → List Nat} {masks : Fin sets → List Nat → Bool}

theorem AnnotatedAt.all_iff (annotated : AnnotatedAt plain marked values masks) (predicate : Symbol × Marks nodes sets → Prop) :
    marked.All predicate ↔ ∀ path label, plain.atAddress path = some label → predicate (label, marksFor values masks path) := by
  rw [Tree.all_iff_atAddress]
  constructor
  · intro every path label found
    exact every path _ (by rw [annotated path, found]; rfl)
  · intro every path entry found
    rw [annotated path] at found
    obtain ⟨label, present, rfl⟩ := Option.map_eq_some_iff.mp found
    exact every path label present

theorem AnnotatedAt.label_iff (annotated : AnnotatedAt plain marked values masks)
    (valid : ∀ i, plain.structure.active (values i)) (label : Symbol) (node : Fin nodes) :
    marked.All (fun here => here.2.node node = true → here.1 = label) ↔ plain.structure.labeled label (values node) := by
  rw [annotated.all_iff]
  constructor
  · intro every
    obtain ⟨actual, found⟩ := valid node
    have exactLabel := every (values node) actual found (by simp [marksFor])
    exact exactLabel ▸ found
  · intro found path actual pathLabel selected
    have same : path = values node := of_decide_eq_true selected
    subst path
    exact Option.some.inj (pathLabel.symm.trans found)

theorem AnnotatedAt.same_iff (annotated : AnnotatedAt plain marked values masks)
    (valid : ∀ i, plain.structure.active (values i)) (left right : Fin nodes) :
    marked.All (fun here => here.2.node left = here.2.node right) ↔ values left = values right := by
  rw [annotated.all_iff]
  constructor
  · intro every
    obtain ⟨label, found⟩ := valid left
    have tested := every (values left) label found
    change decide (values left = values left) = decide (values left = values right) at tested
    exact of_decide_eq_true (tested.symm.trans (by simp))
  · intro equal path label _
    simp only [marksFor, equal]

theorem AnnotatedAt.member_iff (annotated : AnnotatedAt plain marked values masks)
    (valid : ∀ i, plain.structure.active (values i)) (node : Fin nodes) (set : Fin sets) :
    marked.All (fun here => here.2.node node = true → here.2.set set = true) ↔ masks set (values node) = true := by
  rw [annotated.all_iff]
  constructor
  · intro every
    obtain ⟨label, found⟩ := valid node
    exact every (values node) label found (by simp [marksFor])
  · intro membership path label _ selected
    have same : path = values node := of_decide_eq_true selected
    subst path
    exact membership

theorem AnnotatedAt.edge_iff (annotated : AnnotatedAt plain marked values masks)
    (position : Nat) (parent child : Fin nodes) :
    marked.MarkedEdge (fun here => here.2.node parent) (fun here => here.2.node child) position ↔
      plain.structure.child position (values parent) (values child) := by
  rw [Tree.markedEdge_iff_atAddress]
  constructor
  · rintro ⟨path, first, second, atFirst, atSecond, isParent, isChild⟩
    rw [annotated path] at atFirst
    rw [annotated (path ++ [position])] at atSecond
    obtain ⟨left, foundParent, rfl⟩ := Option.map_eq_some_iff.mp atFirst
    obtain ⟨right, foundChild, rfl⟩ := Option.map_eq_some_iff.mp atSecond
    have parentEq : path = values parent := of_decide_eq_true isParent
    have childEq : path ++ [position] = values child := of_decide_eq_true isChild
    exact ⟨childEq.symm.trans (congrArg (· ++ [position]) parentEq), ⟨left, parentEq ▸ foundParent⟩,
      ⟨right, childEq ▸ foundChild⟩⟩
  · rintro ⟨edgeAt, ⟨first, foundParent⟩, ⟨second, foundChild⟩⟩
    refine ⟨values parent, (first, marksFor values masks (values parent)),
      (second, marksFor values masks (values parent ++ [position])), ?_, ?_, ?_, ?_⟩
    · rw [annotated _, foundParent]
      rfl
    · rw [annotated _, ← edgeAt, foundChild]
      rfl
    · simp [marksFor]
    · simp only [marksFor, ← edgeAt, decide_true]

def extraAt {Label Mark : Type} {decorated : Label → Nat}
    (tree : Tree (decoratedArity decorated Mark)) (fallback : Mark) (path : List Nat) : Mark :=
  ((tree.atAddress path).map Prod.snd).getD fallback

theorem label_extraAt {A Mark : Type} {ranked : A → Nat} {tree : Tree (decoratedArity ranked Mark)}
    {path : List Nat} {label : A} {fallback : Mark} (found : tree.unmark.atAddress path = some label) :
    tree.atAddress path = some (label, extraAt tree fallback path) := by
  rw [Tree.unmark_atAddress] at found
  obtain ⟨⟨symbol, mark⟩, read, same⟩ := Option.map_eq_some_iff.mp found
  change symbol = label at same
  subst symbol
  simp [extraAt, read]

theorem extraAt_decoratePaths {A : Type} {ranked : A → Nat} (tree : Tree ranked)
    (flags : List Nat → Bool) {path : List Nat} {label : A} (found : tree.atAddress path = some label) :
    extraAt (tree.decoratePaths flags []) false path = flags path := by
  simp [extraAt, Tree.decoratePaths_atAddress, found]

theorem AnnotatedAt.build_lift {Extra : Type} {largerNodes largerSets : Nat}
    {extra : Tree (decoratedArity (markedArity arity nodes sets) Extra)} (erase : extra.unmark = marked)
    (annotated : AnnotatedAt plain marked values masks)
    (reshape : (Symbol × Marks nodes sets) × Extra → Symbol × Marks largerNodes largerSets)
    (sameArity : ∀ label, markedArity arity largerNodes largerSets (reshape label) =
      decoratedArity (markedArity arity nodes sets) Extra label)
    (fallback : Extra) (newValues : Fin largerNodes → List Nat) (newMasks : Fin largerSets → List Nat → Bool)
    (every : ∀ path label, plain.atAddress path = some label →
      reshape ((label, marksFor values masks path), extraAt extra fallback path) = (label, marksFor newValues newMasks path)) :
    AnnotatedAt plain (extra.relabel reshape sameArity) newValues newMasks := by
  intro path
  have read := annotated path
  rw [← erase] at read
  rw [Tree.relabel_atAddress]
  cases found : plain.atAddress path with
  | none =>
    rw [found, Tree.unmark_atAddress] at read
    cases augmented : extra.atAddress path <;> simp_all
  | some label =>
    rw [found] at read
    rw [label_extraAt (fallback := fallback) read]
    exact congrArg some (every path label found)

theorem AnnotatedAt.liftSet {extra : Tree (decoratedArity (markedArity arity nodes sets) Bool)} (erase : extra.unmark = marked)
    (annotated : AnnotatedAt plain marked values masks) (flag : List Nat → Bool)
    (agrees : ∀ path label, plain.atAddress path = some label → extraAt extra false path = flag path) :
    AnnotatedAt plain (extra.relabel extendSet extendSet_arity) values (Fin.cons flag masks) := by
  refine annotated.build_lift erase extendSet extendSet_arity false values (Fin.cons flag masks) ?_
  intro path label found
  rw [agrees path label found]
  have identical : (Fin.cons (flag path) (marksFor values masks path).set) =
      (marksFor values (Fin.cons flag masks) path).set := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change (label, ({ node := _, set := Fin.cons (flag path) (marksFor values masks path).set } : Marks nodes (sets + 1))) = _
  rw [identical]
  rfl

theorem AnnotatedAt.liftNode {extra : Tree (decoratedArity (markedArity arity nodes sets) Bool)} (erase : extra.unmark = marked)
    (annotated : AnnotatedAt plain marked values masks) (selected : List Nat)
    (agrees : ∀ path label, plain.atAddress path = some label → extraAt extra false path = decide (path = selected)) :
    AnnotatedAt plain (extra.relabel extendNode extendNode_arity) (Fin.cons selected values) masks := by
  refine annotated.build_lift erase extendNode extendNode_arity false (Fin.cons selected values) masks ?_
  intro path label found
  rw [agrees path label found]
  have identical : (Fin.cons (decide (path = selected)) (marksFor values masks path).node) =
      (marksFor (Fin.cons selected values) masks path).node := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change (label, ({ node := Fin.cons (decide (path = selected)) (marksFor values masks path).node, set := _ } : Marks (nodes + 1) sets)) = _
  rw [identical]
  rfl

private theorem AnnotatedAt.extra_has_address
    {extra : Tree (decoratedArity (markedArity arity nodes sets) Bool)} (erase : extra.unmark = marked)
    (annotated : AnnotatedAt plain marked values masks) {path : List Nat} {entry : (Symbol × Marks nodes sets) × Bool}
    (found : extra.atAddress path = some entry) : plain.structure.active path := by
  have read := annotated path
  rw [← erase, Tree.unmark_atAddress, found] at read
  cases expected : plain.atAddress path with
  | none => simp [expected] at read
  | some label => exact ⟨label, expected⟩

theorem AnnotatedAt.singleton_extra
    {extra : Tree (decoratedArity (markedArity arity nodes sets) Bool)} (erase : extra.unmark = marked)
    (annotated : AnnotatedAt plain marked values masks) :
    markCount Prod.snd extra = 1 ↔ ∃ selected, plain.structure.active selected ∧
      ∀ path label, plain.atAddress path = some label → extraAt extra false path = decide (path = selected) := by
  rw [Tree.markCount_one_iff]
  constructor
  · rintro ⟨selected, ⟨entry, atSelected, enabled⟩, unique⟩
    refine ⟨selected, annotated.extra_has_address erase atSelected, ?_⟩
    intro path label found
    have previous := annotated path
    rw [← erase, found] at previous
    have actual := label_extraAt (fallback := false) previous
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact ⟨fun active => unique path ⟨_, actual, active⟩, fun same => by subst path; simp [extraAt, atSelected, enabled]⟩
  · rintro ⟨selected, ⟨label, found⟩, agrees⟩
    have previous := annotated selected
    rw [← erase, found] at previous
    have selectedMark := agrees selected label found
    refine ⟨selected, ⟨_, label_extraAt (fallback := false) previous, by simp [selectedMark]⟩, ?_⟩
    rintro path ⟨entry, present, enabled⟩
    obtain ⟨label, found⟩ := annotated.extra_has_address erase present
    have exactFlag := agrees path label found
    rw [extraAt, present] at exactFlag
    change entry.2 = decide (path = selected) at exactFlag
    exact of_decide_eq_true (exactFlag.symm.trans enabled)

theorem Formula.markedDenote_exact (formula : Formula Symbol nodes sets) (annotated : AnnotatedAt plain marked values masks)
    (valid : ∀ i, plain.structure.active (values i)) :
    formula.markedDenote arity marked ↔ formula.HoldsOn plain.structure values masks := by
  induction formula with
  | truth => rfl
  | labeled label node => exact annotated.label_iff valid label node
  | child position parent child => exact annotated.edge_iff position parent child
  | same first second => exact annotated.same_iff valid first second
  | member node set => exact annotated.member_iff valid node set
  | negate _ ih => simp only [Formula.markedDenote, Formula.HoldsOn, ih annotated valid]
  | both _ _ ihLeft ihRight => simp only [Formula.markedDenote, Formula.HoldsOn, ihLeft annotated valid, ihRight annotated valid]
  | chooseNode body ih =>
    simp only [Formula.markedDenote, Formula.HoldsOn]
    constructor
    · rintro ⟨extra, erase, exactlyOne, satisfied⟩
      obtain ⟨selected, active, agrees⟩ := (annotated.singleton_extra erase).mp exactlyOne
      have validNext : ∀ i, plain.structure.active (Fin.cons (α := fun _ => List Nat) selected values i) := by
        intro i
        exact Fin.cases active (fun j => valid j) i
      exact ⟨selected, active, (ih (annotated.liftNode erase selected agrees) validNext).mp satisfied⟩
    · rintro ⟨selected, active, satisfies⟩
      let flags := fun path => decide (path = selected)
      let extra := marked.decoratePaths flags []
      have erase : extra.unmark = marked := marked.unmark_decoratePaths flags []
      have agrees : ∀ path label, plain.atAddress path = some label → extraAt extra false path = flags path := by
        intro path label found
        have read : marked.atAddress path = some (label, marksFor values masks path) := by rw [annotated _, found]; rfl
        exact extraAt_decoratePaths marked flags read
      have validNext : ∀ i, plain.structure.active (Fin.cons (α := fun _ => List Nat) selected values i) := by
        intro i
        exact Fin.cases active (fun j => valid j) i
      exact ⟨extra, erase, (annotated.singleton_extra erase).mpr ⟨selected, active, agrees⟩,
        (ih (annotated.liftNode erase selected agrees) validNext).mpr satisfies⟩
  | chooseSet body ih =>
    simp only [Formula.markedDenote, Formula.HoldsOn]
    constructor
    · rintro ⟨extra, erase, satisfies⟩
      let flags := extraAt extra false
      exact ⟨flags, (ih (annotated.liftSet erase flags (fun _ _ _ => rfl)) valid).mp satisfies⟩
    · rintro ⟨flags, satisfies⟩
      let extra := marked.decoratePaths flags []
      have erase : extra.unmark = marked := marked.unmark_decoratePaths flags []
      have agrees : ∀ path label, plain.atAddress path = some label → extraAt extra false path = flags path := by
        intro path label found
        have read : marked.atAddress path = some (label, marksFor values masks path) := by rw [annotated _, found]; rfl
        exact extraAt_decoratePaths marked flags read
      exact ⟨extra, erase, (ih (annotated.liftSet erase flags agrees) valid).mpr satisfies⟩

theorem Formula.compileClosed_exact [DecidableEq Symbol] (formula : Formula Symbol 0 0) (tree : Tree arity) :
    (formula.compileClosed arity).accepts tree = true ↔ formula.HoldsOn tree.structure Fin.elim0 Fin.elim0 := by
  rw [formula.compileClosed_markedExact arity]
  have emptyMarks : AnnotatedAt tree (tree.relabel noMarks (noMarks_arity arity)) Fin.elim0 Fin.elim0 := by
    intro path
    rw [Tree.relabel_atAddress]
    have erased : marksFor Fin.elim0 Fin.elim0 path = ⟨Fin.elim0, Fin.elim0⟩ := by
      have emptyNodes : (marksFor (nodes := 0) (sets := 0) Fin.elim0 Fin.elim0 path).node = Fin.elim0 :=
        funext fun i => i.elim0
      have emptySets : (marksFor (nodes := 0) (sets := 0) Fin.elim0 Fin.elim0 path).set = Fin.elim0 :=
        funext fun i => i.elim0
      exact congrArg₂ Marks.mk emptyNodes emptySets
    rw [erased]
    rfl
  exact formula.markedDenote_exact emptyMarks (fun i => i.elim0)

end

end RwLog.Optimized.MsoTree
