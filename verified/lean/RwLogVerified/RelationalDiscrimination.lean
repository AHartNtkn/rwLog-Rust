import RwlogRelational.Funs
import RwLogVerified.DirectReference.ReadScope

/-! Sound one-level discrimination and subterm projection on the scoped DAGs. -/

namespace RwLogVerified.RelationalDiscrimination

open Aeneas Aeneas.Std Result RwLog rwlog_relational
open SourceCertificate (RawTerm TermRecord TermAt rawPattern)

private theorem read_record {terms : Slice TermRecord} {id : Usize} {record : TermRecord}
    (stored : terms.val[id.val]? = some record) :
    terms.index_usize id = .ok record := by simp [Slice.index_usize, stored]

private theorem stored_record {symbols : Slice String} {terms : Slice TermRecord}
    {id : Usize} {raw : RawTerm} (typed : TermAt symbols terms id raw) :
    ∃ record, terms.val[id.val]? = some record := by
  cases typed with
  | var stored | sym stored _ | app stored _ _ _ _ => exact ⟨_, stored⟩

private theorem head_exact {symbols : Slice String} {terms source : Slice TermRecord}
    {root bound : Usize} {left right : RawTerm} {first second : TermRecord} {spell : Nat → Sym}
    (injective : Function.Injective spell)
    (spelled : ∀ (id : Usize) label, symbols.val[id.val]? = some label → spell id.val = label)
    (leftAt : TermAt symbols terms root left) (rightAt : TermAt symbols source bound right)
    (storedLeft : terms.val[root.val]? = some first) (storedRight : source.val[bound.val]? = some second)
    {σ τ : Nat → GTerm} (equal : (rawPattern left).bind σ = (rawPattern right).bind τ) :
    restriction.head first second = .ok true := by
  cases leftAt with
  | var stored =>
    obtain rfl := Option.some.inj (storedLeft.symm.trans stored)
    rfl
  | @sym _ id label stored named =>
    obtain rfl := Option.some.inj (storedLeft.symm.trans stored)
    cases rightAt with
    | var stored =>
      obtain rfl := Option.some.inj (storedRight.symm.trans stored)
      rfl
    | @sym _ other spelling stored namedOther =>
      obtain rfl := Option.some.inj (storedRight.symm.trans stored)
      have same : id = other := UScalar.eq_of_val_eq (injective ((spelled id label named).trans
        ((Term.sym.inj equal).trans (spelled other spelling namedOther).symm)))
      simp [restriction.head, same]
    | app => cases equal
  | app stored _ _ _ _ =>
    obtain rfl := Option.some.inj (storedLeft.symm.trans stored)
    cases rightAt with
    | var stored | app stored _ _ _ _ =>
      obtain rfl := Option.some.inj (storedRight.symm.trans stored)
      rfl
    | sym => cases equal

private theorem app_parts {symbols : Slice String} {terms : Slice TermRecord}
    {root fn arg : Usize} {raw : RawTerm} (typed : TermAt symbols terms root raw)
    (read : terms.val[root.val]? = some (2#u8, fn, arg)) :
    ∃ f a, raw = .App f a ∧ TermAt symbols terms fn f ∧ TermAt symbols terms arg a := by
  cases typed with
  | var stored | sym stored _ => simp [stored] at read
  | app stored _ _ l r =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj (read.symm.trans stored))).2
    exact ⟨_, _, rfl, l, r⟩

private theorem head_total (a b : TermRecord) : ∃ flag, restriction.head a b = .ok flag := by
  obtain ⟨tagA, x, y⟩ := a
  obtain ⟨tagB, u, v⟩ := b
  change ∃ flag, (if tagA = 0#u8 then ok true else if tagB = 0#u8 then ok true
    else if tagA != tagB then ok false else if tagA != 1#u8 then ok true
    else ok (decide (x = u))) = .ok flag
  split_ifs <;> exact ⟨_, rfl⟩

private theorem compatible_roots {terms source : Slice TermRecord} {root bound : Usize}
    {tag other : U8} {f x g y : Usize}
    (a : terms.val[root.val]? = some (tag, f, x)) (b : source.val[bound.val]? = some (other, g, y)) :
    restriction.compatible terms root source bound =
      (if tag = 2#u8 then
         if other = 2#u8 then do
           let l ← terms.index_usize f
           let r ← source.index_usize g
           let checked ← restriction.head l r
           if checked then
             let l' ← terms.index_usize x
             let r' ← source.index_usize y
             restriction.head l' r'
           else ok false
         else restriction.head (tag, f, x) (other, g, y)
       else restriction.head (tag, f, x) (other, g, y)) := by
  rw [restriction.compatible, read_record a, bind_ok, read_record b, bind_ok]
  rfl

theorem compatible_terminates {symbols : Slice String} {terms source : Slice TermRecord}
    {root bound : Usize} {left right : RawTerm}
    (leftAt : TermAt symbols terms root left) (rightAt : TermAt symbols source bound right) :
    ∃ flag, restriction.compatible terms root source bound = .ok flag := by
  obtain ⟨⟨tag, f, x⟩, a⟩ := stored_record leftAt
  obtain ⟨⟨other, g, y⟩, b⟩ := stored_record rightAt
  rw [compatible_roots a b]
  by_cases t : tag = 2#u8
  · subst tag
    by_cases u : other = 2#u8
    · subst other
      obtain ⟨_, _, _, lf, lx⟩ := app_parts leftAt a
      obtain ⟨_, _, _, rg, ry⟩ := app_parts rightAt b
      obtain ⟨l, fAt⟩ := stored_record lf
      obtain ⟨r, gAt⟩ := stored_record rg
      obtain ⟨_, xAt⟩ := stored_record lx
      obtain ⟨_, yAt⟩ := stored_record ry
      obtain ⟨flag, tested⟩ := head_total l r
      simp only [ite_true, read_record fAt, read_record gAt, tested, bind_ok]
      cases flag with
      | false => exact ⟨false, rfl⟩
      | true =>
        simp only [ite_true, read_record xAt, read_record yAt, bind_ok]
        exact head_total _ _
    · simp only [ite_true, u, ite_false]
      exact head_total _ _
  · simp only [t, ite_false]
    exact head_total _ _

/-- No two represented terms with equal instantiated values are excluded by
the extracted compatibility test. Their scope valuations can be independent. -/
theorem compatible_of_equal {symbols : Slice String} {terms source : Slice TermRecord}
    {root bound : Usize} {left right : RawTerm} {spell : Nat → Sym}
    (injective : Function.Injective spell)
    (spelled : ∀ (id : Usize) label, symbols.val[id.val]? = some label → spell id.val = label)
    (leftAt : TermAt symbols terms root left) (rightAt : TermAt symbols source bound right)
    {σ τ : Nat → GTerm} (equal : (rawPattern left).bind σ = (rawPattern right).bind τ) :
    restriction.compatible terms root source bound = .ok true := by
  obtain ⟨⟨tag, f, x⟩, a⟩ := stored_record leftAt
  obtain ⟨⟨other, g, y⟩, b⟩ := stored_record rightAt
  have heads := head_exact injective spelled leftAt rightAt a b equal
  rw [compatible_roots a b]
  by_cases t : tag = 2#u8
  · subst tag
    by_cases u : other = 2#u8
    · subst other
      obtain ⟨_, _, rfl, lf, lx⟩ := app_parts leftAt a
      obtain ⟨_, _, rfl, rg, ry⟩ := app_parts rightAt b
      obtain ⟨sameFn, sameArg⟩ := Term.app.inj equal
      obtain ⟨_, fAt⟩ := stored_record lf
      obtain ⟨_, gAt⟩ := stored_record rg
      obtain ⟨_, xAt⟩ := stored_record lx
      obtain ⟨_, yAt⟩ := stored_record ry
      simp only [ite_true, read_record fAt, read_record gAt,
        head_exact injective spelled lf rg fAt gAt sameFn, bind_ok,
        read_record xAt, read_record yAt, head_exact injective spelled lx ry xAt yAt sameArg]
    · simpa only [ite_true, u, ite_false] using heads
  · simpa only [t, ite_false] using heads

/-- Every handle returned by the extracted projection is well typed in the
bound DAG and denotes the observed term's instantiated value. -/
theorem project_sound {symbols : Slice String} {terms source : Slice TermRecord}
    {root observed bound projected : Usize} {left observedRaw right : RawTerm}
    (leftAt : TermAt symbols terms root left) (observedAt : TermAt symbols terms observed observedRaw)
    (rightAt : TermAt symbols source bound right)
    {σ τ : Nat → GTerm} (equal : (rawPattern left).bind σ = (rawPattern right).bind τ)
    (returned : restriction.project terms root observed source bound = .ok (some projected)) :
    ∃ raw, TermAt symbols source projected raw ∧ (rawPattern observedRaw).bind σ = (rawPattern raw).bind τ := by
  by_cases same : root = observed
  · subst observed
    simp only [restriction.project, ite_true] at returned
    obtain rfl := (Option.some.inj (Result.ok_injective returned)).symm
    exact ⟨right, rightAt, by simpa only [DirectReference.source_unique observedAt leftAt] using equal⟩
  · obtain ⟨⟨tag, f, x⟩, a⟩ := stored_record leftAt
    obtain ⟨⟨other, g, y⟩, b⟩ := stored_record rightAt
    simp only [restriction.project, same, ite_false, read_record a, read_record b, bind_ok] at returned
    change (if tag = 2#u8 then
        if other = 2#u8 then
          if f = observed then ok (some g) else if x = observed then ok (some y) else ok none
        else ok none
      else ok none) = .ok (some projected) at returned
    by_cases t : tag = 2#u8
    · subst tag
      by_cases u : other = 2#u8
      · subst other
        obtain ⟨_, _, rfl, lf, lx⟩ := app_parts leftAt a
        obtain ⟨_, _, rfl, rg, ry⟩ := app_parts rightAt b
        obtain ⟨sameFn, sameArg⟩ := Term.app.inj equal
        by_cases selected : f = observed
        · subst f
          simp only [ite_true] at returned
          obtain rfl := Option.some.inj (Result.ok_injective returned)
          exact ⟨_, rg, by rw [DirectReference.source_unique observedAt lf]; exact sameFn⟩
        · by_cases selectedArg : x = observed
          · subst x
            simp only [selected, ite_false, ite_true] at returned
            obtain rfl := Option.some.inj (Result.ok_injective returned)
            exact ⟨_, ry, by rw [DirectReference.source_unique observedAt lx]; exact sameArg⟩
          · simp [selected, selectedArg] at returned
      · simp [u] at returned
    · simp [t] at returned

end RwLogVerified.RelationalDiscrimination
