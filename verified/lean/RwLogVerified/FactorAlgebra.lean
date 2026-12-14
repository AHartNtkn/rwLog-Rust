import RwLogVerified.FactorMeaning

/-! Exact compositional operations on the driver's immutable family table. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_driver family

variable {ctx : Context} {cells : List Cell} {c d out : Cell} {R S : PRel}

private theorem empty_relation (a : Exact ctx cells .Empty R) : R = ∅ := by
  cases a with
  | empty => rfl
  | product shape => cases shape

private theorem identity_relation (a : Exact ctx cells .Identity R) : R = {p | p.1 = p.2} := by
  cases a with
  | identity => rfl
  | product shape => cases shape

private theorem one_layer {x y : Usize} {flip : Bool}
    (known : Exact ctx cells (.Product x y none flip) R) :
    R = orient flip (Words ctx.spell [(x,y)]) := by
  cases known with
  | product shape => cases shape; rfl

private theorem orient_swap (flip : Bool) (R : PRel) :
    (orient flip R).inv = orient (!flip) R := by
  cases flip <;> rfl

/-- Converse changes the visible orientation and keeps the same product links. -/
theorem converse_exact (a : Exact ctx cells c R) (ran : c.converse = .ok out) :
    Exact ctx cells out R.inv := by
  cases a with
  | unknown => cases Result.ok_injective ran; exact .unknown
  | empty => cases Result.ok_injective ran; exact .empty
  | @point l r x y left right =>
    cases Result.ok_injective ran
    have swapped : PRel.inv {(l,r)} = {(r,l)} := by
      ext ⟨u,v⟩
      simp [PRel.inv, Prod.mk.injEq, and_comm]
    rw [swapped]
    exact .point right left
  | identity =>
    cases Result.ok_injective ran
    have same : PRel.inv {p | p.1 = p.2} = {p | p.1 = p.2} := by
      ext ⟨u,v⟩
      exact eq_comm
    rw [same]
    exact .identity
  | product shape =>
    rw [orient_swap]
    cases shape with
    | single => cases Result.ok_injective ran; exact .product .single
    | cons child tail => cases Result.ok_injective ran; exact .product (.cons child tail)

private theorem union_layer (spell : Nat → Sym) (flip : Bool) (x y : Usize) :
    orient flip (Words spell [(x,x)]) ∪ orient flip (Words spell [(y,y)]) =
      orient flip (Words spell [(x,y)]) := by
  ext ⟨u,v⟩
  cases flip <;> simp [orient, PRel.inv, Words]

theorem union_exact (a : Exact ctx cells c R) (b : Exact ctx cells d S)
    (ran : c.union d = .ok out) : Exact ctx cells out (R ∪ S) := by
  cases c <;> cases d <;> simp only [Cell.union] at ran
  all_goals try
    cases Result.ok_injective ran
    first
    | exact .unknown
    | rw [empty_relation a, Set.empty_union]; exact b
    | rw [empty_relation b, Set.union_empty]; exact a
  rename_i x y tail flip u v other backward
  cases other <;> cases tail <;> try (cases Result.ok_injective ran; exact .unknown)
  dsimp only at ran
  split at ran <;> try (cases Result.ok_injective ran; exact .unknown)
  split at ran <;> try (cases Result.ok_injective ran; exact .unknown)
  split at ran <;> try (cases Result.ok_injective ran; exact .unknown)
  subst_vars
  cases Result.ok_injective ran
  rw [one_layer a, one_layer b, union_layer]
  exact .product .single

private theorem compose_layer {x y u v pos : Usize} {tail : Option Usize}
    (a : Exact ctx cells (.Product x y tail false) R)
    (b : Exact ctx cells (.Product u v none false) S)
    (leftAt : cells[pos.val]? = some (.Product x y tail false)) :
    Exact ctx cells (.Product u v (some pos) false) (R.comp S) := by
  rw [one_layer b]
  have extend (layers : List Layer) :
      (Words ctx.spell layers).comp (Words ctx.spell [(u,v)]) =
        Words ctx.spell ((u,v) :: layers) := by
    ext ⟨l,r⟩
    simp only [PRel.comp, Words, Set.mem_ofPred_eq]
    simp
  cases a with
  | @product _ layers flip shape =>
    have forward : flip = false := by cases shape <;> rfl
    subst flip
    rw [show orient false = id from rfl, id_eq, id_eq, extend]
    exact .product (.cons leftAt shape)

theorem compose_exact {pos : Usize} (a : Exact ctx cells c R) (b : Exact ctx cells d S)
    (leftAt : cells[pos.val]? = some c) (ran : c.compose pos d = .ok out) :
    Exact ctx cells out {p | ∃ m, (p.1,m) ∈ R ∧ (m,p.2) ∈ S} := by
  have emptyLeft (h : R = ∅) : R.comp S = ∅ := by ext; simp [PRel.comp, h]
  have emptyRight (h : S = ∅) : R.comp S = ∅ := by ext; simp [PRel.comp, h]
  have idLeft (h : R = {p | p.1 = p.2}) : R.comp S = S := by ext; simp [PRel.comp, h]
  have idRight (h : S = {p | p.1 = p.2}) : R.comp S = R := by ext; simp [PRel.comp, h]
  change Exact ctx cells out (R.comp S)
  cases c <;> cases d <;> simp only [Cell.compose] at ran
  all_goals try
    cases Result.ok_injective ran
    first
    | exact .unknown
    | rw [emptyLeft (empty_relation a)]; exact .empty
    | rw [emptyRight (empty_relation b)]; exact .empty
    | rw [idLeft (identity_relation a)]; exact b
    | rw [idRight (identity_relation b)]; exact a
  rename_i x y tail flip u v other backward
  cases other <;> cases flip <;> cases backward <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ran <;>
    cases Result.ok_injective ran <;> first | exact .unknown | exact compose_layer a b leftAt

end RwLogVerified.Factor

/-! Exact point restrictions on compiled families, including suspended
membership in a product in either orientation. -/

namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_driver family

variable {ctx : Context} {cells : List Cell} {x y : Usize} {l r : GTerm}
  {c d : Cell} {R S : PRel} {out : Decision}

private theorem restricted (l r : GTerm) (S : PRel) :
    ({(l,r)} : PRel) ∩ S = {p | p = (l,r) ∧ (l,r) ∈ S} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨e, h⟩ => ⟨e, e ▸ h⟩, fun ⟨e, h⟩ => ⟨e, e.symm ▸ h⟩⟩

private theorem restrict_product {a b : Usize} {tail : Option Usize} {flip : Bool} {layers : List Layer}
    (left : Ground ctx x l) (right : Ground ctx y r)
    (shape : Shape cells (.Product a b tail flip) layers flip)
    (ran : family.restrict x y (.Product a b tail flip) = .ok out) :
    ResultAt ctx cells out ({(l,r)} ∩ orient flip (Words ctx.spell layers)) := by
  rw [restricted]
  cases flip <;> simp [family.restrict] at ran <;> subst out
  · exact Pending.checking left right left right shape
  · exact Pending.checking left right right left shape

/-- Identity restriction is decided on canonical ground handles. A product
keeps both handles in their original order for publication, using the
orientation only for the direction of the membership probe. -/
theorem restrict_exact (left : Ground ctx x l) (right : Ground ctx y r)
    (value : Exact ctx cells d S) (ran : family.restrict x y d = .ok out) :
    ResultAt ctx cells out ({(l,r)} ∩ S) := by
  cases value with
  | unknown | point =>
    cases Result.ok_injective ran
    exact Exact.unknown
  | empty =>
    cases Result.ok_injective ran
    rw [Set.inter_empty]
    exact Exact.empty
  | identity =>
    simp only [family.restrict] at ran
    split at ran
    · rename_i same
      subst y
      have equal := SourceIndex.GroundAt.functional left right
      cases Result.ok_injective ran
      have member : (l,r) ∈ ({p | p.1 = p.2} : PRel) := equal
      rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr member)]
      exact Exact.point left right
    · rename_i different
      cases Result.ok_injective ran
      have impossible : l ≠ r := by
        intro equal
        subst r
        exact different (UScalar.eq_of_val_eq (SourceIndex.ground_injective ctx.unique ctx.distinct left right))
      rw [restricted]
      simp only [Set.mem_ofPred_eq, impossible, and_false, Set.ofPred_false]
      exact Exact.empty
  | product shape =>
    cases shape with
    | single => exact restrict_product left right .single ran
    | cons atChild tail => exact restrict_product left right (.cons atChild tail) ran

private theorem point_meet (a : Exact ctx cells (.Point x y) R) (b : Exact ctx cells d S)
    (ran : family.restrict x y d = .ok out) : ResultAt ctx cells out (R ∩ S) := by
  cases a with
  | point left right => exact restrict_exact left right b ran
  | product shape => cases shape

private theorem empty_den (a : Exact ctx cells .Empty R) : R = ∅ := by
  cases a with
  | empty => rfl
  | product shape => cases shape

/-- The extracted intersection is exact for a finished cell or a pending
point restriction. An open result makes no claim about the intersection. -/
theorem meet_exact (a : Exact ctx cells c R) (b : Exact ctx cells d S)
    (ran : family.meet c d = .ok out) : ResultAt ctx cells out (R ∩ S) := by
  cases c <;> cases d <;> simp only [family.meet] at ran
  all_goals first
    | exact point_meet a b ran
    | rw [Set.inter_comm]; exact point_meet b a ran
    | cases Result.ok_injective ran; exact Exact.unknown
    | cases Result.ok_injective ran; rw [empty_den a, Set.empty_inter]; exact Exact.empty
    | cases Result.ok_injective ran; rw [empty_den b, Set.inter_empty]; exact Exact.empty

end RwLogVerified.Factor

/-! A restriction consumes exactly one constructor of its ground endpoint per step. -/
namespace RwLogVerified.Factor

open Aeneas Aeneas.Std Result RwLog rwlog_driver family
open SourceIndex (GroundAt)
open StorageRead (read_slice)

private theorem peel {ctx : Context} {a b code : Usize} {rest : List Layer} {x arg : GTerm} :
    (x, .app (.sym (ctx.spell code.val)) arg) ∈ Words ctx.spell ((a,b)::rest) ↔
      (a = code ∨ b = code) ∧ (x,arg) ∈ Words ctx.spell rest := by
  constructor
  · rintro ⟨t, ht, e|e⟩
    · obtain ⟨h, rfl⟩ := Term.app.inj e
      exact ⟨.inl (UScalar.eq_of_val_eq (ctx.distinct (Term.sym.inj h).symm)), ht⟩
    · obtain ⟨h, rfl⟩ := Term.app.inj e
      exact ⟨.inr (UScalar.eq_of_val_eq (ctx.distinct (Term.sym.inj h).symm)), ht⟩
  · rintro ⟨rfl|rfl, ht⟩
    · exact ⟨_, ht, .inl rfl⟩
    · exact ⟨_, ht, .inr rfl⟩

/-- Well-formed probes never stall, return Open, or suspend without decreasing
the current ground handle in the source DAG. -/
theorem probe_progress {ctx : Context} {cells : Slice Cell} {p : Probe} {R : PRel}
    (ok : Pending ctx cells.val p R) :
    ∃ d, p.step ctx.terms cells = .ok d ∧ ResultAt ctx cells.val d R ∧
      d ≠ .Done .Open ∧ (∀ next, d = .More next → next.current.val < p.current.val) := by
  obtain ⟨⟨i,j⟩,base,current,layer⟩ := p
  cases ok with
  | @checking l r x y layers flip first second baseAt currentAt shape =>
    change Shape cells.val layer layers flip at shape
    change GroundAt ctx.terms.val ctx.spell current.val y at currentAt
    change GroundAt ctx.terms.val ctx.spell base.val x at baseAt
    have form : ∃ a b tail rest, layer = .Product a b tail flip ∧ layers = (a,b)::rest := by
      cases shape <;> exact ⟨_,_,_,_,rfl,rfl⟩
    obtain ⟨a,b,tail,rest,rfl,rfl⟩ := form
    cases currentAt with
    | sym record =>
      refine ⟨.Done .Empty, by simp [Probe.step, read_slice, record], ?_, by simp, by simp⟩
      simp [ResultAt, Words, Exact.empty]
    | @app _ head argId fn arg record _ earlierRight function argument =>
      cases function with
      | app readHead _ _ _ _ =>
        refine ⟨.Done .Empty, by simp [Probe.step, read_slice, record, readHead], ?_, by simp, by simp⟩
        simp [ResultAt, Words, Exact.empty]
      | @sym _ code readHead =>
        simp only [peel]
        by_cases hit : a = code ∨ b = code
        · simp only [hit, true_and]
          cases shape with
          | single =>
            by_cases same : base = argId
            · have eq : x = arg := GroundAt.functional baseAt (same.symm ▸ argument)
              refine ⟨.Done (.Point i j), ?_, ?_, by simp, by simp⟩
              · rcases hit with rfl|rfl <;> simp [Probe.step, read_slice, record, readHead, same]
              · simp [ResultAt, Words, eq]
                exact .point first second
            · have ne : x ≠ arg := by
                intro eq
                subst arg
                exact same (UScalar.eq_of_val_eq
                  (SourceIndex.ground_injective ctx.unique ctx.distinct baseAt argument))
              refine ⟨.Done .Empty, ?_, ?_, by simp, by simp⟩
              · rcases hit with rfl|rfl <;> simp [Probe.step, read_slice, record, readHead, same]
              · simp [ResultAt, Words, ne, Exact.empty]
          | @cons _ _ _ id child _ atChild tailShape =>
            refine ⟨.More ⟨(i,j),base,argId,child⟩, ?_, ?_, by simp, ?_⟩
            · rcases hit with rfl|rfl <;>
                simp [Probe.step, read_slice, record, readHead, family.read, atChild]
            · exact Pending.checking first second baseAt argument tailShape
            · intro next eq
              cases eq
              exact earlierRight
        · refine ⟨.Done .Empty, ?_, ?_, by simp, by simp⟩
          · obtain ⟨ha,hb⟩ := not_or.mp hit
            have na : a.val ≠ code.val := fun e => ha (UScalar.eq_of_val_eq e)
            have nb : b.val ≠ code.val := fun e => hb (UScalar.eq_of_val_eq e)
            simp [Probe.step, read_slice, record, readHead, na, nb]
          · simp [ResultAt, hit, Exact.empty]

theorem probe_exact {ctx : Context} {cells : Slice Cell} {p : Probe} {R : PRel} {d : Decision}
    (ok : Pending ctx cells.val p R) (ran : p.step ctx.terms cells = .ok d) :
    ResultAt ctx cells.val d R := by
  obtain ⟨actual, run, exactAt, _⟩ := probe_progress (cells := cells) ok
  cases Result.ok_injective (run.symm.trans ran)
  exact exactAt

end RwLogVerified.Factor
