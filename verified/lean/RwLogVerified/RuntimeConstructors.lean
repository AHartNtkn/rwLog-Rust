import RwLogVerified.RuntimeConstructorKeys
import RwLogVerified.RuntimeSourceMetadata
import RwLog.Runtime.ScopedEngineCorrect

namespace RwLogVerified.RuntimeConstructors

open Aeneas Aeneas.Std Result ControlFlow rwlog_graph RwLog
open RwLog.Runtime ConstructorSummary
open RuntimeConstructorKeys
open Aeneas.Std.alloc.vec (Vec)

abbrev Bounds := constructors.Bounds
abbrev Head := constructors.PatternHead
abbrev Previous := Option (Slice (Option Bounds))

def HeadAt (label : Usize → Shape) (known : Usize → Prop) (pattern : Pat) : Head → Prop
  | .Variable slot => pattern = .var slot.val
  | .Rigid token => known token ∧ shapeOf pattern = some (label token)
  | .Unknown => True

def CertifiedBound (plan : DecodedPlan) (label : Usize → Shape) (known : Usize → Prop)
    (pc : Nat) (summary : Option Bounds) : Prop :=
  (match summary with | none => True | some key => RuntimeDemand.Normal key ∧ Carries known key) ∧
    Certified plan pc (decoded label summary)

private theorem no_bound (plan : DecodedPlan) (label : Usize → Shape)
    (known : Usize → Prop) (pc : Nat) :
    CertifiedBound plan label known pc (some constructors.Bounds.UNKNOWN) := by
  simp only [CertifiedBound, constructors.Bounds.UNKNOWN, demand.GroundKey.EMPTY, RuntimeDemand.Normal,
    Carries, RuntimeDemand.cells, decoded, decode, Option.toList_none, List.nil_append, List.map_nil, Option.map_some]
  exact ⟨⟨trivial, by simp⟩, .noFacts⟩

theorem equation_bounds_spec (plan : DecodedPlan) (label : Usize → Shape) (known : Usize → Prop)
    (pc : Nat) (left right : Head) (p q : Pat)
    (found : plan.nodes[pc]? = some (.equation p q))
    (encL : HeadAt label known p left) (encR : HeadAt label known q right)
    (canonical : ∀ a b, known a → known b → label a = label b → a = b) :
    constructors.Bounds.equation left right ⦃ summary => CertifiedBound plan label known pc summary ⦄ := by
  cases left <;> cases right <;>
    simp only [constructors.Bounds.equation, demand.GroundKey.one, bind_ok, WP.spec_ok]
  case Variable.Rigid slot id =>
    change p = .var slot.val at encL
    rw [encL] at found
    refine ⟨⟨trivial, ?_⟩, .equationLeft found encR.2⟩
    intro _ _ present
    simp [RuntimeDemand.cells] at present
    exact present.2.symm ▸ encR.1
  case Rigid.Variable id slot =>
    change q = .var slot.val at encR
    rw [encR] at found
    refine ⟨⟨trivial, ?_⟩, .equationRight found encL.2⟩
    intro _ _ present
    simp [RuntimeDemand.cells] at present
    exact present.2.symm ▸ encL.1
  case Rigid.Rigid first second =>
    split
    · rename_i unequal
      rw [WP.spec_ok]
      exact ⟨trivial, .impossibleEquation found encL.2 encR.2
        (fun equal => by simp [canonical first second encL.1 encR.1 equal] at unequal)⟩
    · simpa only [WP.spec_ok] using no_bound plan label known pc
  all_goals exact no_bound plan label known pc

def constructorCode (symbol : Nat → Sym) (constructor : constructors.Constructor) : Shape :=
  (symbol constructor.symbol.val, constructor.arity.val)

def RigidInput (pattern : Nat → Pat) (symbol : Nat → Sym)
    (pc : Nat) (raw : RuntimeMetadata.RawNode) (parent : Option constructors.Constructor) : Prop :=
  match raw with
  | .Var slot => pattern pc = .var slot.val
  | .Sym id => pattern pc = .sym (symbol id.val)
  | .App left right =>
    pattern pc = .app (pattern left.val) (pattern right.val) ∧
    parent.map (constructorCode symbol) = shapeOf (pattern left.val) ∧
    (∀ head, parent = some head → head.arity.val < Usize.max)

theorem rigid_constructor_spec (pattern : Nat → Pat) (symbol : Nat → Sym)
    (pc : Nat) (raw : RuntimeMetadata.RawNode) (parent : Option constructors.Constructor)
    (observed : RigidInput pattern symbol pc raw parent) :
    constructors.rigid_constructor raw parent ⦃ shape =>
      shape.map (constructorCode symbol) = shapeOf (pattern pc) ⦄ := by
  cases raw with
  | Var slot =>
    change pattern pc = .var slot.val at observed
    simp [constructors.rigid_constructor, WP.spec_ok, shapeOf, observed]
  | Sym id =>
    change pattern pc = .sym (symbol id.val) at observed
    simp [constructors.rigid_constructor, WP.spec_ok, shapeOf, observed, constructorCode]
  | App left right =>
    simp only [constructors.rigid_constructor]
    obtain ⟨combined, read, room⟩ := observed
    cases parent with
    | none => simp [WP.spec_ok, combined, shapeOf, ← read]
    | some previous =>
      dsimp only
      step with Usize.add_spec (x := previous.arity) (y := 1#usize) (by have := room previous rfl; scalar_tac)
        as ⟨arity, counted⟩
      simp [combined, shapeOf, ← read, constructorCode]
      scalar_tac

structure TapeAt (plan : DecodedPlan) (pattern : Usize → Pat)
    (instructions : Slice rwlog_graph.plan.Instruction) (terms : Slice Head) : Prop where
  encoded : ∀ (pc : Nat) (code : rwlog_graph.plan.Instruction), instructions.val[pc]? = some code →
    plan.nodes[pc]? = some (RuntimeMetadata.DecodeInstruction pattern code)
  indices : ∀ (pc : Nat) (code : rwlog_graph.plan.Instruction), instructions.val[pc]? = some code →
    match code with
    | .Equation left right => left.val < terms.val.length ∧ right.val < terms.val.length
    | .Choice left right | .Both left right => left.val < pc ∧ right.val < pc
    | .Hide _ body => body.val < pc
    | .Call target _ _ => target.val < instructions.val.length
    | _ => True

def Prefix (valid : Nat → Option Bounds → Prop) (bounds : List (Option Bounds)) : Prop :=
  ∀ (pc : Nat) (record : Option Bounds), bounds[pc]? = some record → valid pc record

def Full (valid : Nat → Option Bounds → Prop) (instructions : Slice rwlog_graph.plan.Instruction)
    (bounds : List (Option Bounds)) : Prop :=
  bounds.length = instructions.val.length ∧ Prefix valid bounds

private theorem extends_prefix {valid : Nat → Option Bounds → Prop} {existing : List (Option Bounds)}
    {next : Option Bounds} (earlier : Prefix valid existing) (new : valid existing.length next) :
    Prefix valid (existing ++ [next]) := by
  intro pc record found
  by_cases old : pc < existing.length
  · exact earlier pc record ((List.getElem?_append_left old).symm ▸ found)
  · have within := (List.getElem?_eq_some_iff.mp found).1
    have atEnd : pc = existing.length := by simp at within; omega
    subst pc
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at found
    simpa using (Option.some.inj found : next = record) ▸ new

private theorem read_index {α : Type} (entries : Slice α) (pc : Usize) (bound : pc.val < entries.val.length) :
    Slice.index_usize entries pc ⦃ entry => entries.val[pc.val]? = some entry ⦄ :=
  WP.spec_mono (Slice.index_usize_spec entries pc bound) (fun _ found =>
    List.getElem?_eq_some_iff.mpr ⟨bound, found.symm⟩)

private theorem weaken_refl (summary : Option Facts) : Weakens summary summary := by
  intro chosen found
  exact ⟨chosen, found, fun _ member => member⟩

private theorem no_choice (summary : Option Facts) : Weakens none summary := by
  simp [Weakens]

def PreviousAt (valid : Nat → Option Bounds → Prop) (instructions : Slice rwlog_graph.plan.Instruction) : Previous → Prop
  | none => True
  | some data => Full valid instructions data.val

set_option maxHeartbeats 1000000 in
theorem pass_spec (plan : DecodedPlan) (pattern : Usize → Pat) (label : Usize → Shape)
    (known : Usize → Prop) (instructions : Slice rwlog_graph.plan.Instruction) (terms : Slice Head)
    (previous : Previous) (tape : TapeAt plan pattern instructions terms)
    (heads : ∀ (id : Usize) head, terms.val[id.val]? = some head → HeadAt label known (pattern id) head)
    (canonical : ∀ a b, known a → known b → label a = label b → a = b)
    (prior : PreviousAt (CertifiedBound plan label known) instructions previous) :
    constructors.pass instructions terms previous ⦃ out => Full (CertifiedBound plan label known) instructions out.val ⦄ := by
  unfold constructors.pass constructors.pass_loop
  apply loop.spec_decr_nat
    (fun s : Previous × Vec (Option Bounds) × Usize => instructions.val.length - s.2.2.val)
    (fun s => s.1 = previous ∧ s.2.2.val ≤ instructions.val.length ∧
      s.2.1.val.length = s.2.2.val ∧ Prefix (CertifiedBound plan label known) s.2.1.val)
  · rintro ⟨header, bounds, pc⟩ ⟨samePrevious, within, size, done⟩
    dsimp only at samePrevious within size done ⊢
    subst header
    unfold constructors.pass_loop.body
    dsimp only
    split
    · have inRange : pc.val < instructions.val.length := by scalar_tac
      have read : constructors.read_instruction instructions pc ⦃ code => instructions.val[pc.val]? = some code ⦄ :=
        read_index instructions pc inRange
      step with read as ⟨code, found⟩
      have decodedCode := tape.encoded pc.val code found
      have indexes := tape.indices pc.val code found
      have child (i : Usize) (earlier : i.val < pc.val) :
          constructors.read_bounds (Vec.deref bounds) i ⦃ b => CertifiedBound plan label known i.val b ⦄ :=
        WP.spec_mono (read_index (Vec.deref bounds) i (by simpa [Vec.deref, size] using earlier))
          (fun value old => done i.val value (by simpa [Vec.deref] using old))
      have extend (row : Option Bounds) (exactRow : CertifiedBound plan label known pc.val row) :
          (Std.bind (Vec.push bounds row) (fun more =>
            Std.bind (pc + 1#usize) (fun next =>
              ok (cont (previous, more, next) : ControlFlow (Previous × Vec (Option Bounds) × Usize) (Vec (Option Bounds)))))) ⦃ result =>
              match result with
              | .done out => Full (CertifiedBound plan label known) instructions out.val
              | .cont state => state.1 = previous ∧ state.2.2.val ≤ instructions.val.length ∧
                  state.2.1.val.length = state.2.2.val ∧ Prefix (CertifiedBound plan label known) state.2.1.val ∧
                  instructions.val.length - state.2.2.val < instructions.val.length - pc.val ⦄ := by
        step with Vec.push_spec bounds row (by scalar_tac) as ⟨nextBounds, appended⟩
        step with Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac) as ⟨next, increments⟩
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [appended, List.length_append, List.length_singleton, size]
          scalar_tac
        · rw [appended]
          exact extends_prefix done (size.symm ▸ exactRow)
      cases code <;> dsimp only
      case Empty =>
        simp only [bind_ok]
        apply WP.spec_mono (extend none ⟨trivial, .empty decodedCode⟩)
        intro result exactResult
        cases result <;> exact exactResult
      case Unit =>
        simp only [bind_ok]
        apply WP.spec_mono (extend _ (no_bound plan label known pc.val))
        intro result exactResult
        cases result <;> exact exactResult
      case Domain _ =>
        simp only [bind_ok]
        apply WP.spec_mono (extend _ (no_bound plan label known pc.val))
        intro result exactResult
        cases result <;> exact exactResult
      case Equation left right =>
        have readL : constructors.read_head terms left ⦃ head => terms.val[left.val]? = some head ⦄ :=
          read_index terms left indexes.1
        have readR : constructors.read_head terms right ⦃ head => terms.val[right.val]? = some head ⦄ :=
          read_index terms right indexes.2
        step with readL as ⟨hL, okL⟩
        step with readR as ⟨hR, okR⟩
        step with equation_bounds_spec plan label known pc.val hL hR (pattern left) (pattern right)
          decodedCode (heads left hL okL) (heads right hR okR) canonical as ⟨out, certified⟩
        apply WP.spec_mono (extend out certified)
        intro result exactResult
        cases result <;> exact exactResult
      case Choice left right =>
        step with child left indexes.1 as ⟨lhs, lc⟩
        step with child right indexes.2 as ⟨rhs, rc⟩
        cases lhs <;> cases rhs
        · simp only [bind_ok]
          apply WP.spec_mono (extend none ⟨trivial, .choice decodedCode lc.2 rc.2 (no_choice _) (no_choice _)⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · simp only [bind_ok]
          apply WP.spec_mono (extend _ ⟨rc.1, .choice decodedCode lc.2 rc.2 (no_choice _) (weaken_refl _)⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · simp only [bind_ok]
          apply WP.spec_mono (extend _ ⟨lc.1, .choice decodedCode lc.2 rc.2 (weaken_refl _) (no_choice _)⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · rename_i l r
          dsimp only
          step with keeps_common label known l r lc.1.1 rc.1.1 lc.1.2
            as ⟨res, normal, ground, keepL, keepR⟩
          apply WP.spec_mono (extend (some res) ⟨⟨normal, ground⟩, .choice decodedCode lc.2 rc.2 keepL keepR⟩)
          intro result exactResult
          cases result <;> exact exactResult
      case Both left right =>
        step with child left indexes.1 as ⟨lhs, lc⟩
        step with child right indexes.2 as ⟨rhs, rc⟩
        cases lhs <;> cases rhs
        · simp only [bind_ok]
          apply WP.spec_mono (extend none ⟨trivial, .both decodedCode lc.2 rc.2 (by simp [BothAt, decoded])⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · simp only [bind_ok]
          apply WP.spec_mono (extend none ⟨trivial, .both decodedCode lc.2 rc.2 (by simp [BothAt, decoded])⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · simp only [bind_ok]
          apply WP.spec_mono (extend none ⟨trivial, .both decodedCode lc.2 rc.2 (by simp [BothAt, decoded])⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · rename_i l r
          dsimp only
          step with merges_both label known l r lc.1.1 rc.1.1 lc.1.2 rc.1.2 canonical
            as ⟨res, fits, merged⟩
          cases res
          · simp only [bind_ok]
            apply WP.spec_mono (extend none ⟨fits, .both decodedCode lc.2 rc.2 merged⟩)
            intro result exactResult
            cases result <;> exact exactResult
          · simp only [bind_ok]
            apply WP.spec_mono (extend _ ⟨fits, .both decodedCode lc.2 rc.2 merged⟩)
            intro result exactResult
            cases result <;> exact exactResult
      case Hide count body =>
        step with child body indexes as ⟨inside, cert⟩
        cases inside
        · simp only [bind_ok]
          apply WP.spec_mono (extend none ⟨trivial, .hide decodedCode cert.2 (by simp [HideAt, decoded])⟩)
          intro result exactResult
          cases result <;> exact exactResult
        · rename_i key
          dsimp only
          step with exports_hidden label known key count cert.1.1 cert.1.2
            as ⟨out, normal, ground, mapped⟩
          apply WP.spec_mono (extend (some out) ⟨⟨normal, ground⟩, .hide decodedCode cert.2 mapped⟩)
          intro result exactResult
          cases result <;> exact exactResult
      case Call target left right =>
        cases previous
        · simp only [bind_ok]
          apply WP.spec_mono (extend _ (no_bound plan label known pc.val))
          intro result exactResult
          cases result <;> exact exactResult
        · rename_i data
          dsimp only
          have prior' : Full (CertifiedBound plan label known) instructions data.val := prior
          have atTarget : constructors.read_bounds data target ⦃ result => CertifiedBound plan label known target.val result ⦄ :=
            WP.spec_mono (read_index data target (by rw [prior'.1]; exact indexes)) (prior'.2 target.val)
          step with atTarget as ⟨body, cert⟩
          cases body
          · simp only [bind_ok]
            apply WP.spec_mono (extend none ⟨trivial, .call decodedCode cert.2 (by simp [CallAt, decoded])⟩)
            intro result exactResult
            cases result <;> exact exactResult
          · rename_i key
            dsimp only
            step with exports_call label known key left right cert.1.1 cert.1.2 canonical
              as ⟨result, fits, mapped⟩
            cases result
            · simp only [bind_ok]
              apply WP.spec_mono (extend none ⟨fits, .call decodedCode cert.2 mapped⟩)
              intro result exactResult
              cases result <;> exact exactResult
            · simp only [bind_ok]
              apply WP.spec_mono (extend _ ⟨fits, .call decodedCode cert.2 mapped⟩)
              intro result exactResult
              cases result <;> exact exactResult
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, done⟩
  · exact ⟨rfl, by simp, rfl, by simp [Prefix, Vec.with_capacity]⟩

set_option maxHeartbeats 600000 in
private theorem mark_emptiness (rows : Vec (Option Bounds)) (storage : Usize) :
    constructors.empty_from_heads_loop rows (Vec.with_capacity Bool storage) 0#usize ⦃ flags =>
      flags.val = rows.val.map Option.isNone ⦄ := by
  unfold constructors.empty_from_heads_loop
  apply loop.spec_decr_nat (fun s : Vec Bool × Usize => rows.val.length - s.2.val)
    (fun s => s.2.val ≤ rows.val.length ∧ s.1.val = (rows.val.take s.2.val).map Option.isNone)
  · rintro ⟨flags, pc⟩ ⟨within, exactPrefix⟩
    dsimp only at within exactPrefix ⊢
    unfold constructors.empty_from_heads_loop.body
    dsimp only
    split
    · have present : pc.val < rows.val.length := by scalar_tac
      have checkedRead : constructors.read_bounds (Vec.deref rows) pc ⦃ row => rows.val[pc.val]? = some row ⦄ := by
        apply WP.spec_mono (read_index (Vec.deref rows) pc (by simpa [Vec.deref] using present))
        intro row exactRead
        simpa [Vec.deref] using exactRead
      step with checkedRead as ⟨summary, read⟩
      have exactIndex := Option.some.inj (read.symm.trans (List.getElem?_eq_getElem present))
      have room : flags.val.length < Usize.max := by
        rw [exactPrefix, List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt present)]
        scalar_tac
      cases summary <;> simp only [bind_ok] <;>
        step with Vec.push_spec flags _ room as ⟨updated, appended⟩ <;>
        step with Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac) as ⟨next, advances⟩
      all_goals
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        have nextIndex : next.val = pc.val + 1 := by scalar_tac
        rw [appended, exactPrefix, nextIndex, List.take_succ_eq_append_getElem present, List.map_append, ← exactIndex]
        rfl
    · rw [WP.spec_ok]
      have eq : pc.val = rows.val.length := by scalar_tac
      change flags.val = rows.val.map Option.isNone
      rw [exactPrefix, eq, List.take_length]
  · exact ⟨by simp, rfl⟩

def EmptyFlagsAt (valid : Nat → Option Bounds → Prop) (instructions : Slice rwlog_graph.plan.Instruction)
    (flags : List Bool) : Prop :=
  flags.length = instructions.val.length ∧ ∀ (pc : Nat), flags[pc]? = some true → valid pc none

/-- Both actual construction passes and their Boolean projection preserve
the exact source certificate at every reported empty address. -/
theorem empty_from_heads_spec (plan : DecodedPlan) (pattern : Usize → Pat) (label : Usize → Shape)
    (known : Usize → Prop) (instructions : Slice rwlog_graph.plan.Instruction) (terms : Slice Head)
    (tape : TapeAt plan pattern instructions terms)
    (heads : ∀ (id : Usize) head, terms.val[id.val]? = some head → HeadAt label known (pattern id) head)
    (canonical : ∀ a b, known a → known b → label a = label b → a = b) :
    constructors.empty_from_heads terms instructions ⦃ output =>
      EmptyFlagsAt (CertifiedBound plan label known) instructions output.val ⦄ := by
  unfold constructors.empty_from_heads
  step with pass_spec plan pattern label known instructions terms none tape heads canonical trivial as ⟨prior, valid⟩
  have anchor : PreviousAt (CertifiedBound plan label known) instructions (some (Vec.deref prior)) :=
    by simpa [PreviousAt, Vec.deref] using valid
  step with pass_spec plan pattern label known instructions terms (some (Vec.deref prior)) tape heads canonical anchor
    as ⟨final, exactFinal⟩
  apply WP.spec_mono (mark_emptiness final final.len)
  intro output sameRows
  refine ⟨by rw [sameRows, List.length_map, exactFinal.1], ?_⟩
  intro pc flagged
  rw [sameRows, List.getElem?_map] at flagged
  cases stored : final.val[pc]? with
  | none => simp [stored] at flagged
  | some bounds =>
    cases bounds with
    | none => exact exactFinal.2 pc none stored
    | some key => simp [stored, Option.isNone] at flagged

theorem refutes_flag_spec (empty : Slice Bool) (instructions pc : Usize) :
    constructors.refutes empty instructions pc ⦃ output =>
      output = true → empty.val[pc.val]? = some true ⦄ := by
  unfold constructors.refutes
  dsimp only
  split
  · simp [WP.spec_ok]
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Bool) empty pc =
          ok empty.val[pc.val]? := rfl
    rw [get, bind_ok]
    cases recorded : empty.val[pc.val]? <;> simp [WP.spec_ok]

/-- The real activation guard refutes only empty scoped demands. -/
theorem refutes_empty_demand (plan : DecodedPlan) (M : Interp)
    (label : Usize → Shape) (known : Usize → Prop)
    (instructions : Slice rwlog_graph.plan.Instruction) (size pc : Usize) (empty : Slice Bool)
    (key : DemandSemantics.Bindings)
    (valid : EmptyFlagsAt (CertifiedBound plan label known) instructions empty.val) :
    constructors.refutes empty size pc ⦃ output =>
      output = true → ScopedEngineCorrect.EmptyDemand plan M ⟨pc.val, key⟩ ⦄ := by
  apply WP.spec_mono (refutes_flag_spec empty size pc)
  intro output implies yes depth σ allowed
  have certificate := valid.2 pc.val (implies yes)
  exact certified_sound plan certificate.2 allowed.2

end RwLogVerified.RuntimeConstructors
