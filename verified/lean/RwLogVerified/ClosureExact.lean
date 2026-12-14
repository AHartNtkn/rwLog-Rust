import RwLogVerified.ClosureModel

/-! A closed table over the checked ground instruction set is a pre-fixed
point of the trusted program, even in the presence of mutually recursive calls. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std RwLog rwlog_certificate
open SourceCertificate (RawExpr RawProgram ExprAt sourceRel)
open DirectReference (sourceProgram source_call_body)
open Factor (Ground Context InputAt)

variable {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {input : machine.Input} {f : Facts}

private theorem bound (valid : InputAt ctx raw query tape input)
    {x : Usize} {l : GTerm} (ground : Ground ctx x l) : x.val ≤ input.terms.val.length := by
  have read := (SourceIndex.ground_iff valid.layout ctx.spell _).mpr ⟨l, ground⟩
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [valid.layout.length, valid.same, ← valid.typed.terms] at lt
  simpa only [alloc.vec.Vec.deref, Slice.from_val] using lt.le

private theorem use_record (valid : InputAt ctx raw query tape input) (closed : Closed input f)
    {i : Usize} {inst : source.Instruction} {record : RelationalSource.Record}
    (atInst : tape.expressions.val[i.val]? = some inst)
    (encoded : RelationalSource.encode tape.bodies.val inst = some record) :
    admissible input record ∧
      ∀ {x y m : Usize} {l r mid : GTerm}, Ground ctx x l → Ground ctx y r → Ground ctx m mid →
      fires f record x y m → (l, r) ∈ relation ctx f i := by
  obtain ⟨rec, stored, ok, step⟩ := closed i (by
    rw [valid.typed.instructions]
    exact (List.getElem?_eq_some_iff.mp atInst).choose)
  rw [recordAt, valid.typed.instructions, valid.bodies, atInst, Option.bind_some, encoded] at stored
  cases Option.some.inj stored
  refine ⟨ok, ?_⟩
  intro x y m l r mid left right middle fired
  exact ⟨x, y, step x y m (bound valid left) (bound valid right) (bound valid middle) fired, left, right⟩

private theorem same_handle {x y : Usize} {l : GTerm} (a : Ground ctx x l) (b : Ground ctx y l) : x = y :=
  UScalar.eq_of_val_eq (SourceIndex.ground_injective ctx.unique ctx.distinct a b)

/-- A name must satisfy every encoded occurrence of its declared body. -/
private def bodies (ctx : Context) (raw : RawProgram) (tape : source.SourceTape) (f : Facts) :
    Name → PRel :=
  fun key => {p | ∀ i e, ExprAt tape i e → (sourceProgram raw).body key = sourceRel e →
    p ∈ relation ctx f i}

private theorem covers (valid : InputAt ctx raw query tape input) (closed : Closed input f)
    {i : Usize} {e : RawExpr} (typed : ExprAt tape i e) :
    denoteAt (sourceProgram raw).sorts.interp (bodies ctx raw tape f) (sourceRel e) ⊆ relation ctx f i := by
  induction typed with
  | zero => exact Set.empty_subset _
  | span inst matched =>
    obtain ⟨adm, step⟩ := use_record valid closed inst rfl
    obtain ⟨_, first, second⟩ := adm rfl
    obtain ⟨l, gl⟩ := (SourceIndex.ground_iff valid.layout ctx.spell _).mp first
    obtain ⟨r, gr⟩ := (SourceIndex.ground_iff valid.layout ctx.spell _).mp second
    rintro ⟨u,v⟩ ⟨σ, hu, hv, _⟩
    have left := GroundCertificate.ground_pattern valid.typed.spells matched.lhs
      (valid.same ▸ gl) σ
    have right := GroundCertificate.ground_pattern valid.typed.spells matched.rhs
      (valid.same ▸ gr) σ
    have lu : u = l := hu.trans left
    have rv : v = r := hv.trans right
    subst u v
    exact step gl gr gl (by simp [fires])
  | or inst _ _ _ _ ihl ihr =>
    obtain ⟨_, step⟩ := use_record valid closed inst rfl
    rintro ⟨l,r⟩ (left | right)
    · obtain ⟨x,y,hit,gl,gr⟩ := ihl left
      exact step gl gr gl (by simp [fires, hit])
    · obtain ⟨x,y,hit,gl,gr⟩ := ihr right
      exact step gl gr gl (by simp [fires, hit])
  | and inst _ _ _ _ ihl ihr =>
    obtain ⟨_, step⟩ := use_record valid closed inst rfl
    rintro ⟨l,r⟩ ⟨left, right⟩
    obtain ⟨x,y,first,gl,gr⟩ := ihl left
    obtain ⟨u,v,second,gu,gv⟩ := ihr right
    obtain rfl := same_handle gl gu
    obtain rfl := same_handle gr gv
    exact step gl gr gl (by simp [fires, first, second])
  | seq inst _ _ _ _ ihl ihr =>
    obtain ⟨_, step⟩ := use_record valid closed inst rfl
    rintro ⟨l,r⟩ ⟨mid, left, right⟩
    obtain ⟨x,m,first,gl,gm⟩ := ihl left
    obtain ⟨n,y,second,gn,gr⟩ := ihr right
    obtain rfl := same_handle gm gn
    exact step gl gr gm (by simp [fires, first, second])
  | conv inst _ _ ih =>
    obtain ⟨_, step⟩ := use_record valid closed inst rfl
    rintro ⟨l,r⟩ mem
    obtain ⟨x,y,hit,gr,gl⟩ := ih mem
    exact step gl gr gl (by simp [fires, hit])
  | call inst named spelled =>
    obtain ⟨entry, body, selected, bodyAt, definition⟩ :=
      source_call_body valid.accepted (.call inst named spelled) inst
    obtain ⟨_, step⟩ := use_record valid closed inst
      (record := (6#u8, entry, 0#usize, 0#usize, 0#usize))
      (by simp [RelationalSource.encode, selected])
    rintro ⟨l,r⟩ mem
    obtain ⟨x,y,hit,gl,gr⟩ := mem entry body bodyAt definition
    exact step gl gr gl (by simp [fires, hit])

theorem closed_at (valid : InputAt ctx raw query tape input)
    (sound : Sound ctx raw tape f) (closed : Closed input f)
    {node : Usize} {expr : RawExpr} (atNode : ExprAt tape node expr) :
    relation ctx f node = (sourceProgram raw).pairs (sourceRel expr) := by
  apply Set.Subset.antisymm
  · rintro ⟨l,r⟩ ⟨x,y,hit,gl,gr⟩
    obtain ⟨a,b,ga,gb,mem⟩ := sound atNode hit
    rw [SourceIndex.GroundAt.functional ga gl, SourceIndex.GroundAt.functional gb gr] at mem
    exact mem
  · have pre : (sourceProgram raw).stepAt (sourceProgram raw).sorts.interp (bodies ctx raw tape f)
        ≤ bodies ctx raw tape f := by
      intro key p mem i e typed eq
      apply covers valid closed typed
      rw [← eq]
      exact mem
    exact Set.Subset.trans (denoteAt_mono _ (OrderHom.lfp_le _ pre) _)
      (covers valid closed atNode)

theorem closed_exact (valid : InputAt ctx raw query tape input)
    (sound : Sound ctx raw tape f) (closed : Closed input f) :
    relation ctx f input.root = (sourceProgram raw).pairs (sourceRel query) := by
  rw [valid.root]
  exact closed_at valid sound closed valid.accepted.queryAt

end RwLogVerified.Closure
