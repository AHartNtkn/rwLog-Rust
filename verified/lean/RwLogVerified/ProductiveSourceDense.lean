import RwLogVerified.ProductiveSourceGraph
import RwLogVerified.SourceValidation

/-! The finite ordered names read by productive capture agree with every
call in a validated dense source table. -/

open Aeneas Aeneas.Std
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified.ProductiveSource

open SourceValidation (DenseProgramAt)

abbrev declared (P : Program) : List Name := P.defs.map Prod.fst

private theorem nameAt_declared {nm : Option Nat → Sym} {names : Nat → Name}
    {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hd : DenseProgramAt nm names arena defs P) {i : Nat} (hi : i < defs.val.length) :
    nameAt (declared P) i = names i := by
  unfold nameAt declared
  rw [hd.names_eq, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem boundedExpr {nm : Option Nat → Sym} {names : Nat → Name}
    {arena : store.Store} {defs : Slice eval.Expr} {P : Program} {e : eval.Expr} {r : Rel}
    (hd : DenseProgramAt nm names arena defs P) (he : ExprAt nm names arena e r)
    (hknown : ∀ n ∈ r.calls, n ∈ declared P) :
    ExprAt nm (nameAt (declared P)) arena e r := by
  induction he with
  | zero => exact .zero
  | span ha => exact .span ha
  | call i =>
    have hi := (hd.mem_names i.val).mp (hknown _ (by simp [RelOf.calls]))
    rw [← nameAt_declared hd hi]
    exact .call i
  | or _ _ il ir =>
    exact .or (il fun n hn => hknown n (List.mem_append.mpr (Or.inl hn)))
      (ir fun n hn => hknown n (List.mem_append.mpr (Or.inr hn)))
  | seq _ _ il ir =>
    exact .seq (il fun n hn => hknown n (List.mem_append.mpr (Or.inl hn)))
      (ir fun n hn => hknown n (List.mem_append.mpr (Or.inr hn)))
  | and _ _ il ir =>
    exact .and (il fun n hn => hknown n (List.mem_append.mpr (Or.inl hn)))
      (ir fun n hn => hknown n (List.mem_append.mpr (Or.inr hn)))
  | conv _ ih => exact .conv (ih hknown)

private theorem body_calls_known (P : Program) (q : Rel) (n : Name)
    (hv : Validation.structural P q = true) :
    ∀ key ∈ (P.body n).calls, key ∈ declared P := by
  have hcalls := (Validation.structural_iff P q).mp hv |>.2.1
  unfold ProgramOf.body
  cases h : P.defs.lookup n with
  | none => simp [RelOf.calls]
  | some body =>
    obtain ⟨earlier, later, hp, _⟩ := List.lookup_eq_some_iff.mp h
    have hbody : (n, body) ∈ P.defs := by simp [hp]
    intro key hk
    apply hcalls
    exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(n, body), hbody, hk⟩))

theorem dense_readProgramAt {nm : Option Nat → Sym} {names : Nat → Name}
    {arena : store.Store} {defs : Slice eval.Expr} {P : Program} {q : Rel}
    (hd : DenseProgramAt nm names arena defs P) (hValid : Validation.structural P q = true) :
    ReadProgramAt nm (declared P) arena defs P := by
  intro i expr hget
  have hi := (List.getElem?_eq_some_iff.mp hget).1
  have he : ExprAt nm names arena expr (P.body (names i)) := by
    simpa only [hget] using hd.programAt i
  rw [nameAt_declared hd hi]
  exact boundedExpr hd he (body_calls_known P q (names i) hValid)

theorem dense_queryAt {nm : Option Nat → Sym} {names : Nat → Name}
    {arena : store.Store} {defs : Slice eval.Expr} {P : Program} {q : Rel} {query : eval.Expr}
    (hd : DenseProgramAt nm names arena defs P) (hValid : Validation.structural P q = true)
    (he : ExprAt nm names arena query q) :
    ExprAt nm (nameAt (declared P)) arena query q :=
  boundedExpr hd he fun n hn => (Validation.structural_iff P q).mp hValid |>.2.1 n
    (List.mem_append.mpr (Or.inl hn))

theorem dense_declared_length {nm : Option Nat → Sym} {names : Nat → Name}
    {arena : store.Store} {defs : Slice eval.Expr} {P : Program}
    (hd : DenseProgramAt nm names arena defs P) : defs.val.length = (declared P).length := by
  simpa only [declared, List.length_map] using hd.entries.length_eq.symm

end RwLogVerified.ProductiveSource
