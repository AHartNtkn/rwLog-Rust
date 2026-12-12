import RwLogVerified.GroundCertificate
import RwLogVerified.SourceFind
import RwLogVerified.DirectTerm.Model

/-! Exact agreement between the retained ground-handle cache and the checked source index. -/

namespace RwLogVerified.FamilyKeys

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open Runtime.Term (Node View HeadAt TermAt slice_get_list deref_list)
open SourceCertificate (TermRecord returnedBind)
open SourceIndex (GroundAt FindAt)
open family_membership
open alloc.vec (Vec)

abbrev GroundView (nodes : Slice Node) (spell : Nat → Sym) (id : Usize) (value : GTerm) : Prop :=
  TermAt nodes spell 0 ⟨id, 0#usize⟩ (value.rename (Empty.elim : Empty → Nat))

def ResolvedAt (input : machine.Input) (spell : Nat → Sym) (value : GTerm) : Resolution → Prop
  | .Invalid => False
  | .Absent => ∀ key : Nat, ¬ GroundAt input.terms.val spell key value
  | .Interned key => GroundAt input.terms.val spell key.val value

structure CacheAt (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym)
    (cache : List Resolution) : Prop where
  length : cache.length ≤ nodes.val.length
  reads : ∀ {id : Usize} {entry : Resolution} {value : GTerm},
    cache[id.val]? = some entry → GroundView nodes spell id value →
      ResolvedAt input spell value entry

theorem CacheAt.empty (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym) :
    CacheAt input nodes spell [] :=
  ⟨Nat.zero_le _, by intro id entry value read; simp at read⟩

def PortAt (input : machine.Input) (nodes : Slice Node) (spell : Nat → Sym) (key : Nat → GTerm) :
    Port → GTerm → Prop
  | .Term id, value => GroundView nodes spell id value
  | .Key id, value => input.term_ground.val[id.val]? = some true ∧ key id.val = value

/-- These are the actual order and backward-link properties checked at source admission. -/
structure IndexAt (input : machine.Input) : Prop where
  perm : (input.term_order.val.map UScalar.val).Perm (List.range input.terms.val.length)
  sorted : (input.term_order.val.filterMap (fun id => input.terms.val[id.val]?)).Pairwise
    SourceIndex.Before
  earlier : ∀ (id left right : Usize), input.terms.val[id.val]? = some (2#u8, left, right) →
    left.val < id.val ∧ right.val < id.val

theorem IndexAt.of_layout {input : machine.Input} {symbolCount : Nat}
    (perm : (input.term_order.val.map UScalar.val).Perm (List.range input.terms.val.length))
    (sorted : (input.term_order.val.filterMap (fun id => input.terms.val[id.val]?)).Pairwise
      SourceIndex.Before)
    (layout : SourceIndex.GroundLayout input.terms.val input.term_ground.val symbolCount) :
    IndexAt input := by
  refine ⟨perm, sorted, ?_⟩
  intro id left right read
  cases layout.records id.val _ read with
  | app _ _ first second _ _ _ => exact ⟨first, second⟩

private theorem exact_search {input : machine.Input} (index : IndexAt input)
    {descriptor : TermRecord} {fuel : Usize} {result : Option (Option Usize) × Usize}
    (executed : source_index.find input.terms.deref input.term_order.deref descriptor fuel =
      .ok result) : FindAt input.terms.val descriptor fuel result := by
  simpa only [deref_list] using SourceIndex.find_exact (by simpa only [deref_list] using index.perm)
    (by simpa only [deref_list] using index.sorted) executed

private def readout : Option (Option Usize) → Option Resolution
  | none => none
  | some found => match found with
    | none => some .Absent
    | some id => some (.Interned id)

private theorem read_lookup {input : machine.Input} (index : IndexAt input)
    {descriptor : TermRecord} {fuel remaining : Usize} {result : Option Resolution}
    (ran : (do
      let (found, rest) ← source_index.find input.terms.deref input.term_order.deref descriptor fuel
      match found with
      | none => ok (none, rest)
      | some selected => match selected with
        | none => ok (some Resolution.Absent, rest)
        | some id => ok (some (Resolution.Interned id), rest)) = .ok (result, remaining)) :
    ∃ found, FindAt input.terms.val descriptor fuel (found, remaining) ∧
      result = readout found := by
  obtain ⟨⟨found, rest⟩, read, packed⟩ := returnedBind ran
  have same : ok (readout found, rest) = ok (result, remaining) := by
    cases found with
    | none => exact packed
    | some selected => cases selected <;> exact packed
  cases Result.ok_injective same
  exact ⟨found, exact_search index read, rfl⟩

private theorem ground_inside {nodes : Slice Node} {spell : Nat → Sym} {id : Usize}
    {value : GTerm} (typed : GroundView nodes spell id value) : id.val < nodes.val.length := by
  cases value with
  | var impossible => cases impossible
  | sym _ =>
    cases typed with
    | sym read => exact (List.getElem?_eq_some_iff.mp read).choose
  | app _ _ =>
    cases typed with
    | app read _ _ => exact (List.getElem?_eq_some_iff.mp read.1).choose

private theorem ground_shape {nodes : Slice Node} {spell : Nat → Sym} {id : Usize}
    {value : GTerm} {node : Node} (typed : GroundView nodes spell id value)
    (stored : nodes.val[id.val]? = some node) :
    match node with
    | .Var _ => False
    | .Sym code => value = .sym (spell code.val)
    | .App left right => ∃ a b, value = .app a b ∧ left.val < id.val ∧ right.val < id.val ∧
        GroundView nodes spell left a ∧ GroundView nodes spell right b := by
  cases value with
  | var impossible => cases impossible
  | sym symbol =>
    cases typed with
    | sym read =>
      have equal := Option.some.inj (stored.symm.trans read)
      subst node
      rfl
  | app a b =>
    cases typed with
    | @app _ l r _ _ head lhs rhs =>
      obtain ⟨read, leftOffset, rightOffset, leftBefore, rightBefore⟩ := head
      have equal := Option.some.inj (stored.symm.trans read)
      subst node
      exact ⟨a, b, rfl, leftBefore, rightBefore,
        (Runtime.Term.view_eq (left := l) (right := ⟨l.term, 0#usize⟩) rfl leftOffset) ▸ lhs,
        (Runtime.Term.view_eq (left := r) (right := ⟨r.term, 0#usize⟩) rfl rightOffset) ▸ rhs⟩

private theorem source_sym {records : List TermRecord} {spell : Nat → Sym}
    (dist : Function.Injective spell) {id : Nat} {value : GTerm} {code : Usize}
    (decoded : GroundAt records spell id value) (shape : value = .sym (spell code.val)) :
    records[id]? = some (1#u8, code, 0#usize) := by
  cases decoded with
  | @sym _ actual read =>
    have equal : actual = code := UScalar.eq_of_val_eq (dist (Term.sym.inj shape))
    exact equal ▸ read
  | app _ _ _ _ _ => cases shape

private theorem source_app {records : List TermRecord} {spell : Nat → Sym}
    {id : Nat} {value a b : GTerm} (decoded : GroundAt records spell id value)
    (shape : value = .app a b) :
    ∃ left right : Usize, records[id]? = some (2#u8, left, right) ∧
      GroundAt records spell left.val a ∧ GroundAt records spell right.val b := by
  cases decoded with
  | sym _ => cases shape
  | app read _ _ first second =>
    obtain ⟨rfl, rfl⟩ := Term.app.inj shape
    exact ⟨_, _, read, first, second⟩

theorem resolve_fuel {input : machine.Input} (index : IndexAt input)
    {cache : Slice Resolution} {node : Node} {fuel remaining : Usize}
    {result : Option Resolution}
    (ran : resolve input cache node fuel = .ok (result, remaining)) :
    remaining.val ≤ fuel.val := by
  cases node with
  | Var _ => exact le_of_eq (congrArg (fun p => p.2.val) (Result.ok_injective ran)).symm
  | Sym code =>
    obtain ⟨_, exactAt, _⟩ := read_lookup index (descriptor := (source.SYMBOL, code, 0#usize)) ran
    exact exactAt.1
  | App left right =>
    simp only [resolve, slice_get_list, bind_ok] at ran
    cases seenLeft : cache.val[left.val]? <;> rw [seenLeft] at ran
    · exact le_of_eq (congrArg (fun p => p.2.val) (Result.ok_injective ran)).symm
    · rename_i lhs
      cases seenRight : cache.val[right.val]? <;> rw [seenRight] at ran
      · cases lhs <;>
          exact le_of_eq (congrArg (fun p => p.2.val) (Result.ok_injective ran)).symm
      · rename_i rhs
        cases lhs <;> cases rhs
        all_goals first
          | exact le_of_eq (congrArg (fun p => p.2.val) (Result.ok_injective ran)).symm
          | rename_i l r
            obtain ⟨_, exactAt, _⟩ := read_lookup index (descriptor := (source.APPLICATION, l, r)) ran
            exact exactAt.1

theorem resolve_exact {input : machine.Input} (index : IndexAt input)
    {nodes : Slice Node} {spell : Nat → Sym} (dist : Function.Injective spell)
    (unique : ∀ i j t, GroundAt input.terms.val spell i t →
      GroundAt input.terms.val spell j t → i = j)
    {cache : Slice Resolution} (cached : CacheAt input nodes spell cache.val)
    {id : Usize} (next : id.val = cache.val.length)
    {node : Node} (stored : nodes.val[id.val]? = some node)
    {value : GTerm} (typed : GroundView nodes spell id value) {fuel remaining : Usize}
    {result : Resolution} (ran : resolve input cache node fuel = .ok (some result, remaining)) :
    ResolvedAt input spell value result := by
  have shape := ground_shape typed stored
  cases node with
  | Var _ => exact shape.elim
  | Sym code =>
    change value = .sym (spell code.val) at shape
    subst value
    obtain ⟨found, picked, relation⟩ := read_lookup index (descriptor := (source.SYMBOL, code, 0#usize)) ran
    cases found with
    | none => cases relation
    | some selected =>
      cases selected with
      | none =>
        cases relation
        intro key decoded
        have correct : input.terms.val[key]? = some (source.SYMBOL, code, 0#usize) :=
          by simpa only [source.SYMBOL] using source_sym dist (code := code) decoded rfl
        simpa using (picked.2 key).mpr correct
      | some key =>
        cases relation
        exact GroundAt.sym (by simpa only [source.SYMBOL] using SourceIndex.FindAt.hit picked)
  | App left right =>
    obtain ⟨a, b, rfl, leftBefore, rightBefore, first, second⟩ := shape
    obtain ⟨lhs, atLeft⟩ : ∃ lhs, cache.val[left.val]? = some lhs :=
      ⟨_, List.getElem?_eq_getElem (next ▸ leftBefore)⟩
    obtain ⟨rhs, atRight⟩ : ∃ rhs, cache.val[right.val]? = some rhs :=
      ⟨_, List.getElem?_eq_getElem (next ▸ rightBefore)⟩
    have leftExact := cached.reads atLeft first
    have rightExact := cached.reads atRight second
    simp only [resolve, slice_get_list, bind_ok, atLeft, atRight] at ran
    have noLeft (missing : ResolvedAt input spell a .Absent) :
        ResolvedAt input spell (.app a b) .Absent := by
      intro k decoded
      obtain ⟨l, _, _, atL, _⟩ := source_app decoded rfl
      exact missing l.val atL
    have noRight (missing : ResolvedAt input spell b .Absent) :
        ResolvedAt input spell (.app a b) .Absent := by
      intro k decoded
      obtain ⟨_, r, _, _, atR⟩ := source_app decoded rfl
      exact missing r.val atR
    cases lhs <;> cases rhs
    case Interned.Interned l r =>
      obtain ⟨found, picked, relation⟩ := read_lookup index
        (descriptor := (source.APPLICATION, l, r)) ran
      cases found with
      | none => cases relation
      | some selected =>
        cases selected with
        | none =>
          cases relation
          intro key decoded
          obtain ⟨actualL, actualR, correct, first, second⟩ := source_app decoded rfl
          have eqL : actualL = l := UScalar.eq_of_val_eq (unique _ _ _ first leftExact)
          have eqR : actualR = r := UScalar.eq_of_val_eq (unique _ _ _ second rightExact)
          subst actualL
          subst actualR
          have matched := (picked.2 key).mpr (by simpa only [source.APPLICATION] using correct)
          simp at matched
        | some key =>
          cases relation
          have correct : input.terms.val[key.val]? = some (2#u8, l, r) :=
            by simpa only [source.APPLICATION] using SourceIndex.FindAt.hit picked
          have child := index.earlier key l r correct
          exact GroundAt.app correct child.1 child.2 leftExact rightExact
    all_goals first
      | exact leftExact.elim
      | exact rightExact.elim
      | have same : result = .Absent :=
          (Option.some.inj (congrArg Prod.fst (Result.ok_injective ran))).symm
        subst result
        first | exact noLeft leftExact | exact noRight rightExact


private theorem cache_push {input : machine.Input} {nodes : Slice Node} {spell : Nat → Sym}
    {cache updated : Vec Resolution} (cached : CacheAt input nodes spell cache.val)
    {node : Node} (stored : nodes.val[cache.val.length]? = some node) {entry : Resolution}
    (exactEntry : ∀ value, GroundView nodes spell cache.len value → ResolvedAt input spell value entry)
    (pushed : cache.push entry = .ok updated) :
    CacheAt input nodes spell updated.val ∧ cache.val <+: updated.val := by
  have inside := (List.getElem?_eq_some_iff.mp stored).choose
  have limit : cache.val.length < Usize.max := by scalar_tac
  have appended := Vec.push_spec cache entry limit
  rw [pushed, WP.spec_ok] at appended
  refine ⟨⟨?_, ?_⟩, ⟨[entry], appended.symm⟩⟩
  · rw [appended, List.length_append]
    simp only [List.length_singleton]
    omega
  · intro id picked value read typed
    rw [appended] at read
    by_cases earlier : id.val < cache.val.length
    · rw [List.getElem?_append_left earlier] at read
      exact cached.reads read typed
    · have bound := (List.getElem?_eq_some_iff.mp read).choose
      simp only [List.length_append, List.length_singleton] at bound
      have atEnd : id.val = cache.val.length := by omega
      have equal : id = cache.len := by scalar_tac
      have same : picked = entry := by
        simpa [List.getElem?_append_right (Nat.le_of_eq atEnd.symm), atEnd] using read.symm
      subst id picked
      exact exactEntry value typed

/-- Every completed prefix poll preserves the physical cache as a prefix and
validates all newly resolved externally ground entries. -/
theorem resolve_prefix_exact {input : machine.Input} (index : IndexAt input)
    {nodes : Slice Node} {spell : Nat → Sym} (dist : Function.Injective spell)
    (unique : ∀ i j t, GroundAt input.terms.val spell i t →
      GroundAt input.terms.val spell j t → i = j)
    {term : Usize} (inside : term.val < nodes.val.length)
    {cache : Vec Resolution} (cached : CacheAt input nodes spell cache.val) {fuel : Usize}
    {out : Bool} {remainingCache : Vec Resolution} {remainingFuel : Usize}
    (ran : resolve_prefix input nodes term cache fuel = .ok (out, remainingCache, remainingFuel)) :
    CacheAt input nodes spell remainingCache.val ∧ cache.val <+: remainingCache.val ∧
      remainingFuel.val ≤ fuel.val ∧ (out = true ↔ term.val < remainingCache.val.length) := by
  generalize measure : fuel.val = work
  induction work using Nat.strong_induction_on generalizing cache fuel with
  | h work ih =>
    unfold resolve_prefix resolve_prefix_loop at ran
    rw [loop.eq_1] at ran
    obtain ⟨event, called, tail⟩ := returnedBind ran
    unfold resolve_prefix_loop.body at called
    dsimp only at called
    by_cases unfinished : cache.len ≤ term
    · have cacheInside : cache.len.val < nodes.val.length := by scalar_tac
      have cacheUnfinished : cache.val.length ≤ term.val := by scalar_tac
      simp only [unfinished, ite_true] at called
      by_cases empty : fuel = 0#usize
      · simp only [empty, ite_true] at called
        obtain rfl := (Result.ok_injective called).symm
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
        exact ⟨cached, List.prefix_refl _, by scalar_tac, by simp [Nat.not_lt.mpr cacheUnfinished]⟩
      · simp only [empty, ite_false] at called
        obtain ⟨charged, charge, afterCharge⟩ := returnedBind called
        have chargeAt := UScalar.sub_equiv fuel 1#usize
        rw [charge] at chargeAt
        have delta : fuel.val = charged.val + 1 := chargeAt.2.1
        have lowered : charged.val < work := by omega
        obtain ⟨node, read, afterRead⟩ := returnedBind afterCharge
        have readAt := Slice.index_usize_spec nodes cache.len cacheInside
        rw [read, WP.spec_ok] at readAt
        have stored : nodes.val[cache.val.length]? = some node := by
          have h : cache.len.val = cache.val.length := by scalar_tac
          simp [h, readAt]
        obtain ⟨⟨entry, left⟩, resolved, afterResolve⟩ := returnedBind afterRead
        have remaining := resolve_fuel index resolved
        cases entry with
        | none =>
          obtain rfl := (Result.ok_injective afterResolve).symm
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
          exact ⟨cached, List.prefix_refl _, remaining.trans (Nat.le_of_lt lowered),
            by simp [Nat.not_lt.mpr cacheUnfinished]⟩
        | some entry =>
          obtain ⟨next, pushed, afterPush⟩ := returnedBind afterResolve
          obtain rfl := (Result.ok_injective afterPush).symm
          have exactCache : CacheAt input nodes spell cache.deref.val := by
            simpa only [deref_list] using cached
          have atLen : cache.len.val = cache.deref.val.length := by
            simp only [deref_list]
            scalar_tac
          have keyNode : nodes.val[cache.len.val]? = some node := by
            simpa only [show cache.len.val = cache.val.length by scalar_tac] using stored
          obtain ⟨nextKnown, extended⟩ := cache_push cached stored
            (fun _ typed => resolve_exact index dist unique exactCache atLen keyNode typed resolved) pushed
          obtain ⟨valid, kept, bounded, doneAt⟩ :=
            ih left.val (by omega) nextKnown tail rfl
          exact ⟨valid, extended.trans kept, bounded.trans
            (remaining.trans (Nat.le_of_lt lowered)), doneAt⟩
    · have complete : term.val < cache.val.length := by scalar_tac
      simp only [unfinished, ite_false] at called
      obtain rfl := (Result.ok_injective called).symm
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact ⟨cached, List.prefix_refl _, Nat.le_of_eq measure, by simp [complete]⟩

/-- Ground reports distinguish an exact miss from a poll without a decision. -/
def KeyResultAt (input : machine.Input) (spell : Nat → Sym) (key : Nat → GTerm) (value : GTerm) :
    Option (Option Usize) → Prop
  | none => True
  | some none => ∀ id : Nat, ¬ GroundAt input.terms.val spell id value
  | some (some id) => GroundAt input.terms.val spell id.val value ∧
      input.term_ground.val[id.val]? = some true ∧ key id.val = value

theorem ground_key_exact {tape : source.SourceTape} {scope : ground.Scope} {spell : Nat → Sym}
    {key : Nat → GTerm} {S : Sorts} (index : IndexAt scope.input)
    (scopeAt : GroundCertificate.ScopeAt tape scope spell key S)
    {nodes : Slice Node} {port : Port} {value : GTerm}
    (wellPort : PortAt scope.input nodes spell key port value)
    {cache : Vec Resolution} (cached : CacheAt scope.input nodes spell cache.val) {fuel : Usize}
    {result : Option (Option Usize)} {remainingCache : Vec Resolution} {remainingFuel : Usize}
    (ran : ground_key scope.input nodes port cache fuel = .ok (result, remainingCache, remainingFuel)) :
    CacheAt scope.input nodes spell remainingCache.val ∧ cache.val <+: remainingCache.val ∧
      remainingFuel.val ≤ fuel.val ∧ KeyResultAt scope.input spell key value result := by
  cases port with
  | Key id =>
    obtain ⟨marked, equal⟩ := wellPort
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ran)
    exact ⟨cached, List.prefix_refl _, le_rfl, equal ▸ (scopeAt.keys _).mp marked, marked, equal⟩
  | Term term =>
    have typed : GroundView nodes spell term value := wellPort
    have inside := ground_inside typed
    have within : ¬term ≥ nodes.len := by scalar_tac
    simp only [ground_key, within, ite_false] at ran
    obtain ⟨⟨done, updated, left⟩, processed, next⟩ := returnedBind ran
    have unique i j t (first : GroundAt scope.input.terms.val spell i t)
        (second : GroundAt scope.input.terms.val spell j t) : i = j :=
      scopeAt.key_injective ((scopeAt.key_at _ _ first).trans (scopeAt.key_at _ _ second).symm)
    obtain ⟨known, kept, bounded, finished⟩ :=
      resolve_prefix_exact index scopeAt.distinct unique inside cached processed
    cases done with
    | false =>
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective next)
      exact ⟨known, kept, bounded, trivial⟩
    | true =>
      obtain ⟨entry, read, served⟩ := returnedBind next
      have resident := finished.mp rfl
      change updated.index_usize term = .ok entry at read
      have entryAt := Vec.index_usize_spec updated term resident
      rw [read, WP.spec_ok] at entryAt
      have recorded : updated.val[term.val]? = some entry := by
        rw [List.getElem?_eq_getElem resident, ← entryAt]
      have exactEntry := known.reads recorded typed
      cases entry with
      | Invalid => exact exactEntry.elim
      | Absent =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective served)
        exact ⟨known, kept, bounded, exactEntry⟩
      | Interned id =>
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective served)
        have equal := scopeAt.key_at id.val value exactEntry
        exact ⟨known, kept, bounded, exactEntry, (scopeAt.keys _).mpr (equal.symm ▸ exactEntry), equal⟩

end RwLogVerified.FamilyKeys
