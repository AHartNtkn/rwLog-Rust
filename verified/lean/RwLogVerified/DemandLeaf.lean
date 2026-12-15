import RwLogVerified.FactorTable

/-! Ground pair membership and backward representability for closed source leaves. -/
namespace RwLogVerified.Demand

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver family
open SourceCertificate (RawProgram RawExpr RawSpan SpanAt TermRecord sourceRel)
open DirectReference (sourceProgram)
open Factor (InputAt Ground Context Words)
open StorageRead (read_slice)

theorem leaf_point (terms : Slice TermRecord) {flags : Slice Bool} {a b : Usize}
    (left : flags.val[a.val]? = some true) (right : flags.val[b.val]? = some true) :
    family.leaf terms flags a b = .ok (.Point a b) := by
  simp [family.leaf, read_slice, left, right]

private def Atomic : Cell → Prop
  | .Product _ _ none false => True
  | .Product .. => False
  | _ => True

set_option maxHeartbeats 800000 in
private theorem leaf_shape (terms : Slice TermRecord) (flags : Slice Bool) (a b : Usize) :
    ∃ c, family.leaf terms flags a b = .ok c ∧ Atomic c := by
  simp only [family.leaf, read_slice, bind_ok]
  repeat' first | exact ⟨_, rfl, trivial⟩ | (casesm* (_ × _); try simp) | split

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
  {input : machine.Input} {a b : Usize} {span : RawSpan} {guards : source.Window} {cell : Cell}

private theorem exact_leaf (valid : InputAt ctx raw query tape input)
    (matched : SpanAt tape span a b guards) (noGuards : guards.first = guards.end)
    (ran : family.leaf input.terms.deref input.term_ground.deref a b = .ok cell) :
    Factor.Exact ctx [] cell ((sourceProgram raw).pairs (sourceRel (.Span span))) ∧ Atomic cell := by
  obtain ⟨_, actual, form⟩ := leaf_shape input.terms.deref input.term_ground.deref a b
  cases Result.ok_injective (ran.symm.trans actual)
  rw [valid.typed.terms, ← valid.same] at ran
  exact ⟨Factor.leaf_exact matched noGuards valid.same
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using valid.layout)
    valid.typed.spells ran (sourceProgram raw).sorts.interp, form⟩

private theorem inverse {R : PRel} (ok : Factor.Exact ctx [] cell R) (form : Atomic cell)
    (closed : cell ≠ .Open) {l r : GTerm} {y : Usize} (ground : Ground ctx y r)
    (mem : (l,r) ∈ R) : ∃ x, Ground ctx x l := by
  cases ok with
  | unknown => exact (closed rfl).elim
  | empty => cases mem
  | point left _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp mem)
    exact ⟨_, left⟩
  | identity => exact ⟨y, (show l = r from mem).symm ▸ ground⟩
  | @product _ _ reversed shape =>
    cases shape with
    | cons atChild _ => simp at atChild
    | single =>
      cases reversed
      · simp [Factor.orient, Words] at mem
        unfold Ground at ground
        rcases mem with rfl | rfl <;> cases ground with
        | app _ _ _ _ arg => exact ⟨_, arg⟩
      · exact False.elim form

theorem leaf_inverse (valid : InputAt ctx raw query tape input)
    (matched : SpanAt tape span a b guards) (noGuards : guards.first = guards.end)
    (ran : family.leaf input.terms.deref input.term_ground.deref a b = .ok cell)
    (closed : cell ≠ .Open) {l r : GTerm} {y : Usize} (ground : Ground ctx y r)
    (mem : (l,r) ∈ (sourceProgram raw).pairs (sourceRel (.Span span))) :
    ∃ x, Ground ctx x l := by
  obtain ⟨ok, form⟩ := exact_leaf valid matched noGuards ran
  exact inverse ok form closed ground mem

private theorem ground_eq {x y : Usize} {l r : GTerm} (left : Ground ctx x l) (right : Ground ctx y r) :
    l = r ↔ x = y := by
  constructor
  · rintro rfl
    exact UScalar.eq_of_val_eq (SourceIndex.ground_injective ctx.unique ctx.distinct left right)
  · rintro rfl
    exact SourceIndex.GroundAt.functional left right

private theorem word_iff {x arg code : Usize} {l t : GTerm}
    (left : Ground ctx x l) (body : Ground ctx arg t) :
    (l, .app (.sym (ctx.spell code.val)) t) ∈ Words ctx.spell [(a,b)] ↔
      arg = x ∧ (code = a ∨ code = b) := by
  have names (d : Usize) : ctx.spell code.val = ctx.spell d.val ↔ code = d :=
    ⟨fun h => UScalar.eq_of_val_eq (ctx.distinct h), by rintro rfl; rfl⟩
  simp [Words, names, ground_eq body left]
  tauto

private theorem marked (flags : Slice Bool) (i : Usize) :
    ∃ hit, closure.marked flags i = .ok hit ∧ (hit = true ↔ flags.val[i.val]? = some true) := by
  simp only [closure.marked, read_slice, bind_ok]
  cases flags.val[i.val]? <;> simp

private theorem prepend_total (terms : Slice TermRecord) (l r x y : Usize) :
    ∃ hit, leaf.prepend terms l r x y = .ok hit := by
  simp only [leaf.prepend, read_slice, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | (casesm* (_ × _); try simp) | split
  all_goals simp
  scalar_tac

theorem accepts_total (terms : Slice TermRecord) (flags : Slice Bool) (a b x y : Usize) :
    ∃ hit, leaf.accepts terms flags a b x y = .ok hit := by
  obtain ⟨_, mx, _⟩ := marked flags x
  obtain ⟨_, my, _⟩ := marked flags y
  obtain ⟨_, ran, _⟩ := leaf_shape terms flags a b
  simp only [leaf.accepts, mx, my, ran, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | apply prepend_total | split

private theorem prepend_exact {x y : Usize} {l r : GTerm} {hit : Bool}
    (left : Ground ctx x l) (right : Ground ctx y r)
    (ran : leaf.prepend ctx.terms a b x y = .ok hit) :
    hit = true ↔ (l,r) ∈ Words ctx.spell [(a,b)] := by
  unfold Ground at right
  cases right with
  | sym stored =>
    simp [leaf.prepend, read_slice, stored] at ran
    cases Result.ok_injective ran
    simp [Words]
  | @app _ head arg fn t stored _ _ fnAt argAt =>
    cases fnAt with
    | app entry _ _ _ _ =>
      simp [leaf.prepend, read_slice, stored, entry] at ran
      cases Result.ok_injective ran
      simp [Words]
    | @sym _ code entry =>
      rw [word_iff (arg := arg) left argAt]
      simp [leaf.prepend, read_slice, stored, entry] at ran
      change (if arg = x then if code = a then ok true else ok (decide (code = b))
        else ok false) = ok hit at ran
      by_cases same : arg = x <;> by_cases label : code = a <;>
        simp [same, label] at ran ⊢ <;> simp [← ran]

private theorem ground_accepts {R : PRel} {flags : Slice Bool} {x y : Usize} {l r : GTerm} {hit : Bool}
    (ok : Factor.Exact ctx [] cell R) (form : Atomic cell) (closed : cell ≠ .Open)
    (ran : family.leaf ctx.terms flags a b = .ok cell)
    (mx : closure.marked flags x = .ok true) (my : closure.marked flags y = .ok true)
    (left : Ground ctx x l) (right : Ground ctx y r)
    (read : leaf.accepts ctx.terms flags a b x y = .ok hit) :
    hit = true ↔ (l,r) ∈ R := by
  simp only [leaf.accepts, mx, my, ran, bind_ok, ite_true] at read
  cases ok with
  | unknown => exact (closed rfl).elim
  | empty => cases Result.ok_injective read; simp
  | @point _ _ u v lhs rhs =>
    simp [ground_eq left lhs, ground_eq right rhs]
    by_cases same : u = x
    · subst u
      simp at read
      simp [← read, eq_comm]
    · simp [same] at read
      simp [← read, Ne.symm same]
  | identity =>
    cases Result.ok_injective read
    simp [ground_eq left right]
  | @product _ _ reversed shape =>
    cases shape with
    | cons atChild _ => simp at atChild
    | single =>
      cases reversed
      · exact prepend_exact left right read
      · exact False.elim form

theorem accepts_exact (valid : InputAt ctx raw query tape input)
    (matched : SpanAt tape span a b guards) (noGuards : guards.first = guards.end)
    (ran : family.leaf input.terms.deref input.term_ground.deref a b = .ok cell)
    (closed : cell ≠ .Open) (x y : Usize) :
    ∃ hit, leaf.accepts input.terms.deref input.term_ground.deref a b x y = .ok hit ∧
      (hit = true ↔ ∃ l r, Ground ctx x l ∧ Ground ctx y r ∧
        (l,r) ∈ (sourceProgram raw).pairs (sourceRel (.Span span))) := by
  obtain ⟨hit, read⟩ := accepts_total input.terms.deref input.term_ground.deref a b x y
  refine ⟨hit, read, ?_⟩
  obtain ⟨ok, form⟩ := exact_leaf valid matched noGuards ran
  obtain ⟨u, mx, hu⟩ := marked input.term_ground.deref x
  obtain ⟨v, my, hv⟩ := marked input.term_ground.deref y
  simp only [Runtime.Term.deref_list, SourceIndex.ground_iff valid.layout ctx.spell] at hu hv
  rw [valid.typed.terms, ← valid.same] at ran read
  constructor
  · intro yes
    have both : u = true ∧ v = true := by
      subst hit
      cases u <;> cases v <;> simp [leaf.accepts, mx, my] at read ⊢
    obtain ⟨l, left⟩ := hu.mp both.1
    obtain ⟨r, right⟩ := hv.mp both.2
    rw [both.1] at mx
    rw [both.2] at my
    exact ⟨l, r, left, right, (ground_accepts ok form closed ran mx my left right read).mp yes⟩
  · rintro ⟨l, r, left, right, mem⟩
    rw [hu.mpr ⟨l, left⟩] at mx
    rw [hv.mpr ⟨r, right⟩] at my
    exact (ground_accepts ok form closed ran mx my left right read).mpr mem

end RwLogVerified.Demand
