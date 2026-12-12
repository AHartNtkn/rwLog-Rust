import RwLogVerified.RuntimeConstructors

/-! Refinement of the native constructor classifier through its borrowed
index. The index adapter exposes its logical lookup and insertion effects. -/

namespace RwLogVerified.RuntimeConstructorIndex

open Aeneas Aeneas.Std Result ControlFlow rwlog_graph RwLog
open RwLog.Runtime ConstructorSummary
open RuntimeConstructors
open Aeneas.Std.alloc.vec (Vec)

abbrev Constructor := constructors.Constructor

def Retains (I : Type) (view : I → Usize → Option Constructor) (before after : I) : Prop :=
  ∀ id data, view before id = some data → view after id = some data

def Canonical (I : Type) (view : I → Usize → Option Constructor) (symbol : Nat → Sym) (index : I) : Prop :=
  ∀ a b ca cb, view index a = some ca → view index b = some cb →
    constructorCode symbol ca = constructorCode symbol cb → a = b

/-- Exact reverse lookups by constructor tuple and symbol spelling give
the canonicality used by the numeric conflict checker. -/
theorem canonical_of_indexes {I : Type} (view : I → Usize → Option Constructor)
    (symbol : Nat → Sym) (index : I) (byConstructor : Constructor → Option Usize)
    (bySymbol : Sym → Option Usize)
    (constructorLookup : ∀ id value, view index id = some value → byConstructor value = some id)
    (symbolLookup : ∀ id value, view index id = some value →
      bySymbol (symbol value.symbol.val) = some value.symbol) :
    Canonical I view symbol index := by
  intro a b x y left right same
  have heads : symbol x.symbol.val = symbol y.symbol.val := congrArg Prod.fst same
  have sameSymbol : x.symbol = y.symbol :=
    Option.some.inj ((symbolLookup a x left).symm.trans
      ((congrArg bySymbol heads).trans (symbolLookup b y right)))
  have sameArity : x.arity = y.arity := UScalar.eq_of_val_eq (congrArg Prod.snd same)
  have sameConstructor : x = y := by
    cases x
    cases y
    simp_all
  subst y
  exact Option.some.inj ((constructorLookup a x left).symm.trans (constructorLookup b x right))

/-- Successful lookup and interning use one immutable index assignment.
Interning may reuse a prior ID, and every surviving ID keeps its payload. -/
structure IndexAt {I : Type} (implementation : constructors.ConstructorIndex I)
    (view : I → Usize → Option Constructor) (symbol : Nat → Sym) (valid : I → Prop) : Prop where
  names : ∀ index, valid index → Canonical I view symbol index
  read : ∀ index id constructor, valid index → view index id = some constructor →
    implementation.get index id ⦃ read => read = constructor ⦄
  intern : ∀ index constructor, valid index →
    implementation.intern index constructor ⦃ result =>
      valid result.2 ∧ view result.2 result.1 = some constructor ∧ Retains I view index result.2 ⦄

def HeadRecord {I : Type} (view : I → Usize → Option Constructor) (symbol : Nat → Sym)
    (pattern : Nat → Pat) (index : I) (pc : Nat) : Head → Prop
  | .Variable slot => pattern pc = .var slot.val
  | .Rigid id => ∃ value, view index id = some value ∧
      shapeOf (pattern pc) = some (constructorCode symbol value) ∧ value.arity.val ≤ pc
  | .Unknown => shapeOf (pattern pc) = none

def HeadsReadout {I : Type} (view : I → Usize → Option Constructor) (symbol : Nat → Sym)
    (pattern : Nat → Pat) (index : I) (heads : List Head) : Prop :=
  ∀ (pc : Nat) head, heads[pc]? = some head → HeadRecord view symbol pattern index pc head

private theorem head_preserved {I : Type} (view : I → Usize → Option Constructor)
    (symbol : Nat → Sym) (pattern : Nat → Pat) {before after : I}
    (retains : Retains I view before after) {pc : Nat} {head : Head}
    (main : HeadRecord view symbol pattern before pc head) :
    HeadRecord view symbol pattern after pc head := by
  cases head with
  | Variable _ => exact main
  | Unknown => exact main
  | Rigid id =>
    obtain ⟨value, occupied, meaning, bound⟩ := main
    exact ⟨value, retains id value occupied, meaning, bound⟩

private theorem read_slice {α : Type} (entries : Slice α) (pc : Usize) (bound : pc.val < entries.val.length) :
    Slice.index_usize entries pc ⦃ value => entries.val[pc.val]? = some value ⦄ :=
  WP.spec_mono (Slice.index_usize_spec entries pc bound) (fun _ found =>
    List.getElem?_eq_some_iff.mpr ⟨bound, found.symm⟩)

variable {I : Type} {impl : constructors.ConstructorIndex I}
variable {view : I → Usize → Option Constructor} {symbol : Nat → Sym} {valid : I → Prop}

private theorem finish_head (indexLaw : IndexAt impl view symbol valid)
    (pattern : Nat → Pat) (state : I) (pc : Nat) (raw : RuntimeMetadata.RawNode)
    (parent : Option Constructor) (stateValid : valid state)
    (input : RigidInput pattern symbol pc raw parent)
    (arity : ∀ shape, shapeOf (pattern pc) = some shape → shape.2 ≤ pc) :
    (Std.bind (constructors.rigid_constructor raw parent) (fun value =>
      match value with
      | none => ok (.Unknown, state)
      | some constructor => Std.bind (impl.intern state constructor) (fun result => ok (.Rigid result.1, result.2)))) ⦃ result =>
      valid result.2 ∧ Retains I view state result.2 ∧ HeadRecord view symbol pattern result.2 pc result.1 ⦄ := by
  step with rigid_constructor_spec pattern symbol pc raw parent input as ⟨value, exactHead⟩
  cases value with
  | none =>
    rw [WP.spec_ok]
    exact ⟨stateValid, fun _ _ record => record, exactHead.symm⟩
  | some concrete =>
    dsimp only
    step with indexLaw.intern state concrete stateValid as ⟨entry, good, stored, untouched⟩
    obtain ⟨id, next⟩ := entry
    exact ⟨good, untouched, concrete, stored, exactHead.symm, arity _ exactHead.symm⟩

private theorem parent_head (indexLaw : IndexAt impl view symbol valid)
    (pattern : Nat → Pat) (state : I) (head : Head) (pc : Nat)
    (stateValid : valid state) (known : HeadRecord view symbol pattern state pc head) :
    (match head with
      | .Variable _ | .Unknown => ok none
      | .Rigid id => Std.bind (impl.get state id) (fun found => ok (some found))) ⦃ parent =>
      parent.map (constructorCode symbol) = shapeOf (pattern pc) ∧
      ∀ ctor, parent = some ctor → ctor.arity.val ≤ pc ⦄ := by
  cases head with
  | Variable slot =>
    change pattern pc = .var slot.val at known
    simp [WP.spec_ok, known, shapeOf]
  | Unknown =>
    change shapeOf (pattern pc) = none at known
    simp [WP.spec_ok, known]
  | Rigid id =>
    obtain ⟨concrete, occupied, exactShape, within⟩ := known
    dsimp only
    step with indexLaw.read state id concrete stateValid occupied as ⟨found, result⟩
    subst found
    refine ⟨exactShape.symm, ?_⟩
    intro ctor eq
    exact (Option.some.inj eq) ▸ within

theorem classify_spec (indexLaw : IndexAt impl view symbol valid)
    (terms : Slice RuntimeMetadata.RawNode) (pattern : Nat → Pat)
    (arena : RuntimeMetadata.OrderedArena terms pattern)
    (spelling : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (state : I) (stateValid : valid state) (pc : Usize) (raw : RuntimeMetadata.RawNode)
    (actual : terms.val[pc.val]? = some raw) (heads : Slice Head) (length : heads.val.length = pc.val)
    (prior : HeadsReadout view symbol pattern state heads.val) :
    constructors.classify impl raw heads state ⦃ result =>
      valid result.2 ∧ Retains I view state result.2 ∧ HeadRecord view symbol pattern result.2 pc.val result.1 ⦄ := by
  cases raw with
  | Var slot =>
    simp only [constructors.classify, WP.spec_ok]
    exact ⟨stateValid, fun _ _ record => record, arena.variable_at pc.val slot actual⟩
  | Sym code =>
    unfold constructors.classify
    dsimp only
    have read := spelling pc.val code actual
    apply finish_head indexLaw pattern state pc.val (.Sym code) none stateValid read
    intro shape known
    simp only [read, shapeOf] at known
    have same := Option.some.inj known
    subst shape
    simp
  | App left right =>
    unfold constructors.classify
    dsimp only
    obtain ⟨smaller, _, composite⟩ := arena.application pc.val left right actual
    have read : constructors.read_head heads left ⦃ head => HeadRecord view symbol pattern state left.val head ⦄ :=
      WP.spec_mono (read_slice heads left (by rw [length]; exact smaller)) (prior left.val)
    step with read as ⟨head, known⟩
    have parentBound : (match head with
      | .Variable _ => ok none
      | .Rigid id => Std.bind (impl.get state id) (fun found => ok (some found))
      | .Unknown => ok none) ⦃ parent =>
        parent.map (constructorCode symbol) = shapeOf (pattern left.val) ∧
        ∀ ctor, parent = some ctor → ctor.arity.val ≤ left.val ⦄ := by
      cases head <;> exact parent_head indexLaw pattern state _ left.val stateValid known
    step with parentBound as ⟨parent, parentShape, parentArity⟩
    have room : ∀ c, parent = some c → c.arity.val < Usize.max := by
      intro c known
      have := parentArity c known
      scalar_tac
    apply finish_head indexLaw pattern state pc.val (.App left right) parent stateValid
      ⟨composite, parentShape, room⟩
    intro shape known
    rw [composite, shapeOf, ← parentShape] at known
    cases parent with
    | none => cases known
    | some ctor =>
      have exactly : (constructorCode symbol ctor).1 = shape.1 ∧ (constructorCode symbol ctor).2 + 1 = shape.2 := by
        exact Prod.mk.inj (Option.some.inj known)
      rw [← exactly.2]
      have bound := parentArity ctor rfl
      change ctor.arity.val + 1 ≤ pc.val
      omega

private theorem append_shape {state : I} {pattern : Nat → Pat} {before : List Head} {new : Head}
    (prior : HeadsReadout view symbol pattern state before)
    (added : HeadRecord view symbol pattern state before.length new) :
    HeadsReadout view symbol pattern state (before ++ [new]) := by
  intro pc head read
  by_cases earlier : pc < before.length
  · exact prior pc head ((List.getElem?_append_left earlier).symm ▸ read)
  · have valid := (List.getElem?_eq_some_iff.mp read).1
    have this : pc = before.length := by simp at valid; omega
    subst pc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at read
    exact (Option.some.inj read : new = head) ▸ added

/-- The actual native walk reads each prior head at its issued term ID.
Both newly interned and reused constructor IDs denote the exact term shape. -/
theorem pattern_heads_spec (indexLaw : IndexAt impl view symbol valid)
    (terms : Slice RuntimeMetadata.RawNode) (pattern : Nat → Pat)
    (arena : RuntimeMetadata.OrderedArena terms pattern)
    (spelling : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (initial : I) (initialValid : valid initial) :
    constructors.pattern_heads impl terms initial ⦃ out =>
      valid out.2 ∧ Retains I view initial out.2 ∧
      out.1.val.length = terms.val.length ∧ HeadsReadout view symbol pattern out.2 out.1.val ⦄ := by
  unfold constructors.pattern_heads constructors.pattern_heads_loop
  apply loop.spec_decr_nat
    (fun s : I × Vec Head × Usize => terms.val.length - s.2.2.val)
    (fun s => valid s.1 ∧ Retains I view initial s.1 ∧ s.2.2.val ≤ terms.val.length ∧
      s.2.1.val.length = s.2.2.val ∧ HeadsReadout view symbol pattern s.1 s.2.1.val)
  · rintro ⟨state, heads, pc⟩ ⟨stateValid, retained, within, count, prior⟩
    dsimp only at stateValid retained within count prior ⊢
    unfold constructors.pattern_heads_loop.body
    dsimp only
    split
    · have inRange : pc.val < terms.val.length := by scalar_tac
      have read : constructors.read_term terms pc ⦃ raw => terms.val[pc.val]? = some raw ⦄ :=
        read_slice terms pc inRange
      step with read as ⟨raw, actual⟩
      step with classify_spec indexLaw terms pattern arena spelling state stateValid pc raw actual
        (Vec.deref heads) (by simpa [Vec.deref] using count) (by simpa [Vec.deref] using prior)
        as ⟨head, nextState, good, stable, observed⟩
      step with Vec.push_spec heads head (by scalar_tac) as ⟨extended, appended⟩
      step with Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac) as ⟨next, increment⟩
      refine ⟨good, fun id data stored => stable id data (retained id data stored),
        by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [appended, List.length_append, List.length_singleton, count]
        scalar_tac
      · rw [appended]
        exact append_shape (fun id payload record => head_preserved view symbol pattern stable (prior id payload record))
          (count.symm ▸ observed)
    · rw [WP.spec_ok]
      exact ⟨stateValid, retained, by scalar_tac, prior⟩
  · exact ⟨initialValid, fun _ _ entry => entry, by simp, rfl, by simp [HeadsReadout, Vec.with_capacity]⟩


def labelAt (view : I → Usize → Option Constructor) (symbol : Nat → Sym) (index : I) (id : Usize) : Shape :=
  ((view index id).map (constructorCode symbol)).getD ("", 0)

def HasCode (view : I → Usize → Option Constructor) (index : I) (id : Usize) : Prop :=
  ∃ data, view index id = some data

private theorem key_head {pattern : Nat → Pat} {state : I} {pc : Nat} {head : Head}
    (known : HeadRecord view symbol pattern state pc head) :
    HeadAt (labelAt view symbol state) (HasCode view state) (pattern pc) head := by
  cases head with
  | Variable _ => exact known
  | Unknown => trivial
  | Rigid id =>
    obtain ⟨data, fits, shape, _⟩ := known
    exact ⟨⟨data, fits⟩, by simpa [labelAt, fits] using shape⟩

private theorem names_at (indexLaw : IndexAt impl view symbol valid) (state : I) (good : valid state) :
    ∀ a b, HasCode view state a → HasCode view state b →
      labelAt view symbol state a = labelAt view symbol state b → a = b := by
  rintro a b ⟨ca, l⟩ ⟨cb, r⟩ same
  exact indexLaw.names state good a b ca cb l r (by simpa [labelAt, l, r] using same)

def SourceFlagsAt (plan : DecodedPlan) (instructions : Slice rwlog_graph.plan.Instruction)
    (flags : List Bool) : Prop :=
  flags.length = instructions.val.length ∧ ∀ (pc : Nat), flags[pc]? = some true → Certified plan pc none

/-- Both actual declaration walks now consume the shape classifications
returned by the Rust walker itself. Only the immutable arena and index
readouts cross this refinement boundary. -/
theorem empty_indexed_spec (indexLaw : IndexAt impl view symbol valid)
    (plan : DecodedPlan) (terms : Slice RuntimeMetadata.RawNode) (pattern : Nat → Pat)
    (instructions : Slice rwlog_graph.plan.Instruction)
    (tape : RuntimeMetadata.SourceTape plan pattern terms instructions)
    (arena : RuntimeMetadata.OrderedArena terms pattern)
    (spelling : ∀ (pc : Nat) (code : Usize), terms.val[pc]? = some (.Sym code) →
      pattern pc = .sym (symbol code.val))
    (initial : I) (initialValid : valid initial) :
    constructors.empty_indexed impl terms instructions initial ⦃ out =>
      valid out.2 ∧ Retains I view initial out.2 ∧ SourceFlagsAt plan instructions out.1.val ⦄ := by
  unfold constructors.empty_indexed
  step with pattern_heads_spec indexLaw terms pattern arena spelling initial initialValid
    as ⟨heads, index, good, retained, count, exactHeads⟩
  have tapeHeads : TapeAt plan (fun id => pattern id.val) instructions (Vec.deref heads) := by
    constructor
    · exact tape.instruction
    · intro pc code atPc
      have limits := tape.bounds pc code atPc
      cases code
      case Equation => simpa [Vec.deref, count] using limits
      all_goals exact limits
  have checked (id : Usize) head (read : (Vec.deref heads).val[id.val]? = some head) :
      HeadAt (labelAt view symbol index) (HasCode view index) (pattern id.val) head :=
    key_head (exactHeads id.val head (by simpa [Vec.deref] using read))
  step with empty_from_heads_spec plan (fun id => pattern id.val) (labelAt view symbol index) (HasCode view index)
    instructions (Vec.deref heads) tapeHeads checked (names_at indexLaw index good)
    as ⟨flags, flagAt⟩
  exact ⟨good, retained, flagAt.1, fun pc marked => (flagAt.2 pc marked).2⟩

theorem actual_refutes (plan : DecodedPlan) (M : Interp)
    (instructions : Slice rwlog_graph.plan.Instruction) (size pc : Usize) (empty : Slice Bool)
    (key : DemandSemantics.Bindings) (verified : SourceFlagsAt plan instructions empty.val) :
    constructors.refutes empty size pc ⦃ answer =>
      answer = true → ScopedEngineCorrect.EmptyDemand plan M ⟨pc.val, key⟩ ⦄ := by
  apply WP.spec_mono (refutes_flag_spec empty size pc)
  intro _ safe pruned depth σ allowed
  exact certified_sound plan (verified.2 pc.val (safe pruned)) allowed.2

end RwLogVerified.RuntimeConstructorIndex
