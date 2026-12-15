import RwLogVerified.DemandModel
import RwLogVerified.DemandLeaf

/-! Demand-relative fixed point semantics. A bounded instruction constrains
both endpoints even if it was never demanded. Other instructions need only
be complete on requested pairs of representable ground terms. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std RwLog rwlog_certificate rwlog_driver
open SourceCertificate (RawExpr RawProgram ExprAt sourceRel)
open DirectReference (sourceProgram source_call_body)
open Factor (Ground Context InputAt)
open SourceIndex.GroundAt (functional)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {input : machine.Input} {asked f : Facts}

private theorem in_width (valid : InputAt ctx raw query tape input)
    {x : Usize} {l : GTerm} (ground : Ground ctx x l) : x.val < width input := by
  have read := (SourceIndex.ground_iff valid.layout ctx.spell _).mpr ⟨l, ground⟩
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [valid.layout.length, valid.same, ← valid.typed.terms] at lt
  simpa only [width, alloc.vec.Vec.deref, Slice.from_val] using Nat.lt_succ_of_lt lt

private def represented (ctx : Context) (p : GTerm × GTerm) :=
  (∃ x, Ground ctx x p.1) ∧ (∃ y, Ground ctx y p.2)

private theorem ground_span (valid : InputAt ctx raw query tape input)
    {a b : Usize} {span : SourceCertificate.RawSpan} {guards : source.Window}
    (matched : SourceCertificate.SpanAt tape span a b guards)
    (left : input.term_ground.val[a.val]? = some true)
    (right : input.term_ground.val[b.val]? = some true)
    {p : GTerm × GTerm} (mem : p ∈ (sourceProgram raw).pairs (sourceRel (.Span span))) :
    represented ctx p := by
  obtain ⟨l, gl⟩ := (SourceIndex.ground_iff valid.layout ctx.spell _).mp left
  obtain ⟨r, gr⟩ := (SourceIndex.ground_iff valid.layout ctx.spell _).mp right
  obtain ⟨σ, hu, hv, _⟩ := mem
  have lu : p.1 = l := hu.trans (GroundCertificate.ground_pattern valid.typed.spells matched.lhs
    (valid.same ▸ gl) σ)
  have rv : p.2 = r := hv.trans (GroundCertificate.ground_pattern valid.typed.spells matched.rhs
    (valid.same ▸ gr) σ)
  exact ⟨⟨a, lu.symm ▸ gl⟩, ⟨b, rv.symm ▸ gr⟩⟩

/-- Coverage is conditional on a request. Representability holds independently
of requests so a join can choose a handle for its intermediate value. -/
private structure Covered (ctx : Context) (input : machine.Input) (asked f : Facts)
    (i : Usize) (p : GTerm × GTerm) : Prop where
  bounded : AllGround input ∨ Bounded input i → represented ctx p
  complete : ∀ {x y}, Ground ctx x p.1 → Ground ctx y p.2 → asked i x y → f i x y

/-- Each declared name must satisfy coverage at every encoding of its body.
This interpretation will be a pre-fixed point of the trusted program. -/
private def bodies (ctx : Context) (raw : RawProgram) (tape : source.SourceTape)
    (input : machine.Input) (asked f : Facts) : Name → PRel :=
  fun key => {p | ∀ i e, ExprAt tape i e → (sourceProgram raw).body key = sourceRel e →
    Covered ctx input asked f i p}

/-- Each new fact follows from already sound facts or an accepted source leaf. -/
theorem trigger_sound
    {i : Usize} {e : RawExpr} {x y m : Usize} {recd : RelationalSource.Record}
    (valid : InputAt ctx raw query tape input) (sound : Sound ctx raw tape f)
    (typed : ExprAt tape i e) (read : recordAt input i = some recd)
    (good : Supported input recd) (hit : trigger input f recd x y m) :
    ∃ l r, Ground ctx x l ∧ Ground ctx y r ∧ (l,r) ∈ (sourceProgram raw).pairs (sourceRel e) := by
  unfold recordAt at read
  rw [valid.typed.instructions] at read
  cases typed with
  | zero inst =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [trigger, fires] at hit
  | @span _ span a b guards inst matched =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    obtain ⟨noGuards, cell, ran, supported⟩ := good rfl
    obtain ⟨yes, result, iff⟩ := Demand.accepts_exact valid matched noGuards ran supported x y
    exact iff.mp (by simpa [trigger, result] using hit)
  | or inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [trigger, fires] at hit
    rcases hit with first | second
    · obtain ⟨l, r, gl, gr, member⟩ := sound left first
      exact ⟨l, r, gl, gr, .inl member⟩
    · obtain ⟨l, r, gl, gr, member⟩ := sound right second
      exact ⟨l, r, gl, gr, .inr member⟩
  | and inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [trigger, fires] at hit
    obtain ⟨l, r, gl, gr, first⟩ := sound left hit.1
    obtain ⟨l', r', gl', gr', second⟩ := sound right hit.2
    obtain rfl := functional gl gl'
    obtain rfl := functional gr gr'
    exact ⟨l, r, gl, gr, first, second⟩
  | seq inst _ _ left right =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [trigger, fires] at hit
    obtain ⟨l, mid, gl, gm, first⟩ := sound left hit.1
    obtain ⟨mid', r, gm', gr, second⟩ := sound right hit.2
    obtain rfl := functional gm gm'
    exact ⟨l, r, gl, gr, mid, first, second⟩
  | conv inst _ child =>
    simp [inst, RelationalSource.encode] at read
    subst recd
    simp [trigger, fires] at hit
    obtain ⟨r, l, gr, gl, member⟩ := sound child hit
    exact ⟨l, r, gl, gr, member⟩
  | @call _ _ _ spelling inst named spelled =>
    obtain ⟨entry, body, selected, bodyAt, definition⟩ :=
      source_call_body valid.accepted (.call inst named spelled) inst
    simp [inst, RelationalSource.encode, valid.bodies, selected] at read
    subst recd
    simp [trigger, fires] at hit
    have call : (sourceProgram raw).pairs (.call spelling) = (sourceProgram raw).pairs (sourceRel body) := by
      rw [← definition]
      exact ProgramOf.meaningAt_eq _ _ _
    rw [sourceRel, call]
    exact sound bodyAt hit

private theorem at_node {i : Usize} {r : RelationalSource.Record}
    (read : recordAt input i = some r) : i.val < nodes input := by
  unfold recordAt at read
  by_contra outside
  rw [List.getElem?_eq_none (Nat.le_of_not_lt outside)] at read
  cases read

private theorem supported (selected : Selected input) {i : Usize} {r : RelationalSource.Record}
    (read : recordAt input i = some r) : Supported input r := by
  obtain ⟨_, stored, h⟩ := selected.2.1 _ (at_node read)
  cases Option.some.inj (stored.symm.trans read)
  exact h

private theorem right_represented (valid : InputAt ctx raw query tape input)
    (selected : Selected input) {i : Usize} {e : RawExpr} {r : RelationalSource.Record}
    (typed : ExprAt tape i e) (read : recordAt input i = some r) (op : r.1 = 1#u8)
    {l t : GTerm} {y : Usize} {ρ : Name → PRel} (ground : Ground ctx y t)
    (mem : (l,t) ∈ denoteAt (sourceProgram raw).sorts.interp ρ (sourceRel e)) :
    ∃ x, Ground ctx x l := by
  obtain ⟨empty, c, ran, closed⟩ := supported selected read op
  rw [recordAt, valid.typed.instructions] at read
  cases typed with
  | @span _ _ a b guards inst matched =>
    simp [inst, RelationalSource.encode] at read
    subst r
    exact Demand.leaf_inverse valid matched empty ran closed ground mem
  | call inst named spelled =>
    obtain ⟨_, _, stored, _, _⟩ := source_call_body valid.accepted (.call inst named spelled) inst
    simp [inst, RelationalSource.encode, valid.bodies, stored] at read
    subst r
    cases op
  | zero inst | or inst _ _ _ _ | and inst _ _ _ _ | seq inst _ _ _ _ | conv inst _ _ =>
    simp [inst, RelationalSource.encode] at read
    subst r
    cases op

private theorem encoded (valid : InputAt ctx raw query tape input)
    {i : Usize} {inst : source.Instruction} {r : RelationalSource.Record}
    (atInst : tape.expressions.val[i.val]? = some inst)
    (record : RelationalSource.encode tape.bodies.val inst = some r) :
    recordAt input i = some r := by
  rw [recordAt, valid.typed.instructions, valid.bodies, atInst, Option.bind_some, record]

/-- Either order of evaluation discharges both requests. The second demand
is required only after the first has produced a fact. -/
private theorem discharge {a b p q : Prop} {rev : Bool}
    (needed : if rev then b ∧ (q → a) else a ∧ (p → b))
    (left : a → p) (right : b → q) : p ∧ q := by
  split at needed
  · have seen := right needed.1
    exact ⟨left (needed.2 seen), seen⟩
  · have seen := left needed.1
    exact ⟨seen, right (needed.2 seen)⟩

private theorem covers (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (closed : DemandClosed input asked f) {i : Usize} {e : RawExpr} (typed : ExprAt tape i e) :
    ∀ {p}, p ∈ denoteAt (sourceProgram raw).sorts.interp (bodies ctx raw tape input asked f)
      (sourceRel e) → Covered ctx input asked f i p := by
  have zero : (0#usize).val < width input := Nat.zero_lt_succ _
  induction typed with
  | zero => intro _ mem; cases mem
  | @span _ _ a b guards inst matched =>
    have read := encoded valid inst rfl
    obtain ⟨empty, c, ran, supportedLeaf⟩ := supported selected read rfl
    intro p mem
    constructor
    · intro h
      have adm : admissible input (1#u8, a, b, guards.first, guards.end) := by
        rcases h with all | marked
        · obtain ⟨_, stored, adm⟩ := all _ (at_node read)
          cases Option.some.inj (stored.symm.trans read)
          exact adm
        · simpa [Rule] using marked.unfold read
      obtain ⟨_, left, right⟩ := adm rfl
      exact ground_span valid matched left right mem
    · intro x y gl gr request
      obtain ⟨yes, result, iff⟩ := Demand.accepts_exact valid matched empty ran supportedLeaf x y
      have found := iff.mpr ⟨_, _, gl, gr, mem⟩
      apply (closed _ _ _ _ request read _ zero).2
      simp [trigger, result, found]
  | or inst _ _ _ _ ihl ihr =>
    have read := encoded valid inst rfl
    intro p mem
    constructor
    · intro h
      rcases h with all | marked
      · exact mem.elim (fun l => (ihl l).bounded (.inl all)) (fun r => (ihr r).bounded (.inl all))
      · have both := marked.unfold read
        simp [Rule] at both
        obtain ⟨_, left, _, right⟩ := both
        exact mem.elim (fun l => (ihl l).bounded (.inr left)) (fun r => (ihr r).bounded (.inr right))
    · intro x y gl gr request
      obtain ⟨needed, step⟩ := closed _ _ _ _ request read _ zero
      simp [needs] at needed
      apply step
      simp [trigger, fires]
      exact mem.imp (fun l => (ihl l).complete gl gr needed.1) (fun r => (ihr r).complete gl gr needed.2)
  | and inst _ _ _ _ ihl ihr =>
    have read := encoded valid inst rfl
    rintro p ⟨l, r⟩
    have left := ihl l
    have right := ihr r
    constructor
    · rintro (all | marked)
      · exact left.bounded (.inl all)
      have either := marked.unfold read
      simp [Rule] at either
      exact either.elim (fun h => left.bounded (.inr h.2)) (fun h => right.bounded (.inr h.2))
    · intro x y gl gr request
      obtain ⟨needed, step⟩ := closed _ _ _ _ request read _ zero
      simp [needs] at needed
      apply step
      simp [trigger, fires]
      exact discharge needed (left.complete gl gr) (right.complete gl gr)
  | seq inst _ _ _ rhs ihl ihr =>
    have read := encoded valid inst rfl
    rintro ⟨l,r⟩ ⟨mid, a, b⟩
    have left := ihl a
    have right := ihr b
    constructor
    · rintro (all | marked)
      · exact ⟨(left.bounded (.inl all)).1, (right.bounded (.inl all)).2⟩
      have both := marked.unfold read
      simp [Rule] at both
      obtain ⟨_, first, _, second⟩ := both
      exact ⟨(left.bounded (.inr first)).1, (right.bounded (.inr second)).2⟩
    · intro x y gl gr request
      -- Outside the all-ground fragment the right operand is a closed leaf.
      -- Its input is recoverable from the requested output's subterms.
      have witness : ∃ m, Ground ctx m mid := by
        rcases selected.2.2.2 with all | ⟨leaves, _⟩
        · exact (right.bounded (.inl all)).1
        obtain ⟨_, stored, leaf⟩ := leaves _ (at_node read)
        cases Option.some.inj (stored.symm.trans read)
        obtain ⟨_, body, op⟩ := leaf rfl
        exact right_represented valid selected rhs body op gr b
      obtain ⟨m, gm⟩ := witness
      obtain ⟨needed, step⟩ := closed _ _ _ _ request read _ (in_width valid gm)
      simp [needs] at needed
      apply step
      simp [trigger, fires]
      exact discharge needed (left.complete gl gm) (right.complete gm gr)
  | conv inst _ _ ih =>
    have read := encoded valid inst rfl
    rintro ⟨l,r⟩ mem
    have child := ih (p := (r,l)) mem
    constructor
    · rintro (all | marked)
      · exact (child.bounded (.inl all)).symm
      have one := marked.unfold read
      simp [Rule] at one
      exact (child.bounded (.inr one.2)).symm
    · intro x y gl gr request
      obtain ⟨needed, step⟩ := closed _ _ _ _ request read _ zero
      simp [needs] at needed
      apply step
      simpa [trigger, fires] using child.complete gr gl needed
  | call inst named spelled =>
    obtain ⟨entry, body, stored, typed, definition⟩ :=
      source_call_body valid.accepted (.call inst named spelled) inst
    have read := encoded valid inst (r := (6#u8, entry, 0#usize, 0#usize, 0#usize))
      (by simp [RelationalSource.encode, stored])
    intro p mem
    have child := mem entry body typed definition
    constructor
    · rintro (all | marked)
      · exact child.bounded (.inl all)
      have one := marked.unfold read
      simp [Rule] at one
      exact child.bounded (.inr one.2)
    · intro x y gl gr request
      obtain ⟨needed, step⟩ := closed _ _ _ _ request read _ zero
      simp [needs] at needed
      apply step
      simpa [trigger, fires] using child.complete gl gr needed

private theorem covered_at (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (closed : DemandClosed input asked f) {i : Usize} {e : RawExpr} (typed : ExprAt tape i e)
    {p : GTerm × GTerm} (member : p ∈ (sourceProgram raw).pairs (sourceRel e)) :
    Covered ctx input asked f i p := by
  have pre : (sourceProgram raw).stepAt (sourceProgram raw).sorts.interp
      (bodies ctx raw tape input asked f) ≤ bodies ctx raw tape input asked f := by
    intro key pair mem j body atBody eq
    apply covers valid selected closed atBody
    rw [← eq]
    exact mem
  exact covers valid selected closed typed (denoteAt_mono _ (OrderHom.lfp_le _ pre) _ member)

/-- Independently of whether the producer has finite denotation, each
requested handle pair is decided exactly when its queue drains. -/
theorem key_exact (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (sound : Sound ctx raw tape f) (closed : DemandClosed input asked f)
    {i x y : Usize} {e : RawExpr} {l r : GTerm} (typed : ExprAt tape i e)
    (left : Ground ctx x l) (right : Ground ctx y r) (request : asked i x y) :
    f i x y ↔ (l,r) ∈ (sourceProgram raw).pairs (sourceRel e) := by
  constructor
  · intro known
    obtain ⟨a,b,ga,gb,mem⟩ := sound typed known
    rw [functional ga left, functional gb right] at mem
    exact mem
  · intro mem
    exact (covered_at valid selected closed typed mem).complete left right request

/-- Complete root demand turns the conditional coverage proof into equality
with the full source denotation, including recursive definitions. -/
theorem demand_exact (valid : InputAt ctx raw query tape input) (selected : Selected input)
    (sound : Sound ctx raw tape f) (closed : DemandClosed input asked f)
    (all : ∀ x y : Usize, x.val < width input → y.val < width input → asked input.root x y) :
    relation ctx f input.root = (sourceProgram raw).pairs (sourceRel query) := by
  have root : ExprAt tape input.root query := valid.root.symm ▸ valid.accepted.queryAt
  apply Set.Subset.antisymm
  · rintro ⟨l,r⟩ ⟨x,y,hit,gl,gr⟩
    obtain ⟨a,b,ga,gb,mem⟩ := sound root hit
    rw [functional ga gl, functional gb gr] at mem
    exact mem
  · intro p mem
    have covered := covered_at valid selected closed root mem
    obtain ⟨⟨x,gl⟩, ⟨y,gr⟩⟩ := covered.bounded (selected.2.2.2.imp_right And.right)
    exact ⟨x, y, covered.complete gl gr (all x y (in_width valid gl) (in_width valid gr)), gl, gr⟩

end RwLogVerified.Closure
