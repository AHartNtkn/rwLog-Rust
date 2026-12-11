import RwLog.Optimized.SortDecision
import RwLogVerified.FinitePlanHelpers
import RwLogVerified.SearchInspect

/-!
# Refinement of the Rust ground-sort decision

The Rust declaration and constructor lookups retain their input order.
Ground term identifiers represent the same first-order constructor terms
that appear in the source membership and constraint rules.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.SortDecision

open RwLogVerified.FinitePlan (GroundAt ground_spec groundMemo_empty groundPending
  groundPending_card_le)

variable {nm : Option Nat → Sym}

private def symbol (nm : Option Nat → Sym) (word : U32) : Sym :=
  nm (some word.val)

private theorem symbol_inj (hnm : Function.Injective nm) :
    Function.Injective (symbol nm) := by
  intro x y h
  have he := Option.some.inj (hnm h)
  scalar_tac

private def decodeCase (nm : Option Nat → Sym) (c : sort_decision.Case) :
    Sym × List (Option Name) :=
  (symbol nm c.constructor, c.children.val.map (Option.map (symbol nm)))

private def decodeExcluded (nm : Option Nat → Sym) (entry : U32 × Usize) : Sym × Nat :=
  (symbol nm entry.1, entry.2.val)

private def decodeDefault (nm : Option Nat → Sym) (d : sort_decision.DefaultCase) :
    List (Sym × Nat) × Option Name :=
  (d.excluded.val.map (decodeExcluded nm), d.child_sort.map (symbol nm))

private def decodeDeclaration (nm : Option Nat → Sym) (decl : sort_decision.Declaration) :
    Name × SortDef :=
  (symbol nm decl.name, ⟨decl.cases.val.map (decodeCase nm), decl.default.map (decodeDefault nm)⟩)

/-- The native table encodes every source declaration in its original order. -/
def SortsAt (nm : Option Nat → Sym) (sorts : Slice sort_decision.Declaration) (S : Sorts) : Prop :=
  sorts.val.map (decodeDeclaration nm) = S

/-- Allowance for inspecting a handle, clearing the ground memo, and visiting
the distinct arena nodes reachable from the input. -/
def validationBudget (nodes : Nat) : Nat := 3 + 4 * nodes

private theorem valid_ground_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena (validationBudget arena.nodes.val.length)) :
    sort_decision.valid_ground arena term ⦃ b out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + validationBudget arena.nodes.val.length ∧
        (b = true ↔ ∃ g, GroundAt nm arena.nodes.val term.val g) ⦄ := by
  unfold sort_decision.valid_ground
  unfold validationBudget at hr ⊢
  step with inspect_store_spec arena term hi (hr.mono (by omega))
    as ⟨value, a1, hvalue, hn1, hi1, ht1⟩
  cases value with
  | none =>
    change WP.spec (ok (false, a1)) _
    rw [WP.spec_ok]
    refine ⟨hi1, hn1, by omega, ⟨by simp, ?_⟩⟩
    rintro ⟨g, hg⟩
    have he := List.getElem?_eq_getElem hg.repr.lt
    rw [← hvalue] at he
    contradiction
  | some node =>
    change WP.spec (do let a2 ← store.Store.clear a1 .A; finite_plan.ground a2 term) _
    have hr1 : Room a1 1 := by unfold Room at hr ⊢; omega
    step with clear_spec a1 .A hi1 hr1 as ⟨a2, hn2, ht2, hi2, hm, _⟩
    have hn := hn2.trans hn1
    have ht : term.val < a2.nodes.val.length := by
      rw [hn]
      exact (List.getElem?_eq_some_iff.mp hvalue.symm).1
    have hp := groundPending_card_le a2
    rw [hn] at hp
    have hr2 : Room a2 (1 + 4 * (groundPending a2).card) := by
      unfold Room at hr ⊢
      omega
    refine WP.spec_mono (ground_spec (nm := nm) a2 term hi2 ht (groundMemo_empty (nm := nm) hm) hr2) ?_
    rintro ⟨b, out⟩ h
    have hcost := h.accounted
    exact ⟨h.inv, h.nodes.trans hn, by omega, by simpa only [hn] using h.answer⟩

private theorem declaration_loop_spec (hnm : Function.Injective nm)
    (sorts : Slice sort_decision.Declaration) (key : U32) (cursor : Usize)
    (hc : cursor.val ≤ sorts.val.length) :
    sort_decision.declaration_loop sorts key cursor ⦃ out =>
      out.map (fun d => (decodeDeclaration nm d).2) =
        ((sorts.val.drop cursor.val).map (decodeDeclaration nm)).lookup (symbol nm key) ⦄ := by
  unfold sort_decision.declaration_loop
  let wanted := ((sorts.val.drop cursor.val).map (decodeDeclaration nm)).lookup (symbol nm key)
  apply loop.spec_decr_nat (fun i : Usize => sorts.val.length - i.val)
    (fun i => i.val ≤ sorts.val.length ∧
      ((sorts.val.drop i.val).map (decodeDeclaration nm)).lookup (symbol nm key) = wanted)
  · intro i ⟨hi, hlook⟩
    unfold sort_decision.declaration_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : i.val < sorts.val.length := by scalar_tac
      step with Slice.index_usize_spec sorts i hb as ⟨d, hd⟩
      rw [List.drop_eq_getElem_cons hb, ← hd, List.map_cons] at hlook
      have he : symbol nm key = symbol nm d.name ↔ d.name = key :=
        (symbol_inj hnm).eq_iff.trans eq_comm
      split
      · rename_i hm
        rw [WP.spec_ok]
        simpa [wanted, List.lookup, decodeDeclaration, he, hm] using hlook
      · rename_i hn
        have hfalse : (symbol nm key == symbol nm d.name) = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact hn (he.mp (beq_iff_eq.mp h))
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have hn' : next.val = i.val + 1 := by scalar_tac
        refine ⟨by omega, ?_, by omega⟩
        rw [hn']
        simpa [List.lookup, decodeDeclaration, hfalse] using hlook
    · rename_i hge
      have hend : i.val = sorts.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [wanted, hend, List.lookup] using hlook
  · exact ⟨hc, rfl⟩

private theorem declaration_spec (hnm : Function.Injective nm)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (hS : SortsAt nm sorts S) (key : U32) :
    sort_decision.declaration sorts key ⦃ out =>
      out.map (fun d => (decodeDeclaration nm d).2) = S.lookup (symbol nm key) ⦄ := by
  unfold sort_decision.declaration
  refine WP.spec_mono (declaration_loop_spec hnm sorts key 0#usize (by simp)) ?_
  intro out h
  unfold SortsAt at hS
  simpa [hS] using h

private def matchesCase (ctor : U32) (arity : Usize) (c : sort_decision.Case) : Bool :=
  decide (c.constructor = ctor ∧ c.children.val.length = arity.val)

private theorem case_of_loop_spec (cases : Slice sort_decision.Case) (ctor : U32)
    (arity cursor : Usize) (hc : cursor.val ≤ cases.val.length) :
    sort_decision.case_of_loop cases ctor arity cursor ⦃ out =>
      out = (cases.val.drop cursor.val).find? (matchesCase ctor arity) ⦄ := by
  unfold sort_decision.case_of_loop
  let wanted := (cases.val.drop cursor.val).find? (matchesCase ctor arity)
  apply loop.spec_decr_nat (fun i : Usize => cases.val.length - i.val)
    (fun i => i.val ≤ cases.val.length ∧
      (cases.val.drop i.val).find? (matchesCase ctor arity) = wanted)
  · intro i ⟨hi, hlook⟩
    unfold sort_decision.case_of_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : i.val < cases.val.length := by scalar_tac
      step with Slice.index_usize_spec cases i hb as ⟨c, he⟩
      rw [List.drop_eq_getElem_cons hb, ← he] at hlook
      have skip (hno : ¬ matchesCase ctor arity c = true) :
          (cases.val.drop (i.val + 1)).find? (matchesCase ctor arity) = wanted :=
        (List.find?_cons_of_neg hno).symm.trans hlook
      split
      · rename_i hctor
        split
        · rename_i ha
          have hyes : matchesCase ctor arity c = true := by
            simp [matchesCase, hctor, show c.children.val.length = arity.val by scalar_tac]
          rw [WP.spec_ok]
          exact (List.find?_cons_of_pos hyes).symm.trans hlook
        · rename_i ha
          have hn : c.children.val.length ≠ arity.val := by scalar_tac
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have he : next.val = i.val + 1 := by scalar_tac
          exact ⟨by omega, he.symm ▸ skip (by simp [matchesCase, hn]), by omega⟩
      · rename_i hctor
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have he : next.val = i.val + 1 := by scalar_tac
        exact ⟨by omega, he.symm ▸ skip (by simp [matchesCase, hctor]), by omega⟩
    · rename_i hge
      have he : i.val = cases.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [he] using hlook
  · exact ⟨hc, rfl⟩

private theorem case_of_spec (hnm : Function.Injective nm)
    (cases : Slice sort_decision.Case) (ctor : U32) (arity : Usize) (d : SortDef)
    (hc : cases.val.map (decodeCase nm) = d.cases) :
    sort_decision.case_of cases ctor arity ⦃ out =>
      out.map (fun c => (decodeCase nm c).2) = d.caseOf (symbol nm ctor) arity.val ∧
        ∀ c, out = some c → c.children.val.length = arity.val ⦄ := by
  unfold sort_decision.case_of
  refine WP.spec_mono (case_of_loop_spec cases ctor arity 0#usize (by simp)) ?_
  intro out h
  have he : out = cases.val.find? (matchesCase ctor arity) := by simpa using h
  constructor
  · rw [he, SortDef.caseOf, ← hc, List.find?_map, Option.map_map]
    have hp :
        (fun c : Sym × List (Option Name) => decide (c.1 = symbol nm ctor ∧ c.2.length = arity.val))
          ∘ decodeCase nm = matchesCase ctor arity := by
      funext candidate
      simp [decodeCase, matchesCase, (symbol_inj hnm).eq_iff]
    rw [hp]
    rfl
  · intro c hs
    have hm := List.find?_some (he.symm.trans hs)
    exact (of_decide_eq_true hm).2

private theorem excluded_loop_spec (hnm : Function.Injective nm) (keys : Slice (U32 × Usize))
    (ctor : U32) (arity cursor : Usize) (hc : cursor.val ≤ keys.val.length) :
    sort_decision.is_excluded_loop keys ctor arity cursor ⦃ b =>
      b = true ↔ (symbol nm ctor, arity.val) ∈ (keys.val.drop cursor.val).map (decodeExcluded nm) ⦄ := by
  unfold sort_decision.is_excluded_loop
  let query := (symbol nm ctor, arity.val)
  let wanted := query ∈ (keys.val.drop cursor.val).map (decodeExcluded nm)
  apply loop.spec_decr_nat (fun i : Usize => keys.val.length - i.val)
    (fun i => i.val ≤ keys.val.length ∧
      (query ∈ (keys.val.drop i.val).map (decodeExcluded nm) ↔ wanted))
  · intro i ⟨hi, hlook⟩
    unfold sort_decision.is_excluded_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : i.val < keys.val.length := by scalar_tac
      step with Slice.index_usize_spec keys i hb as ⟨f, n, he⟩
      rw [List.drop_eq_getElem_cons hb, ← he, List.map_cons, List.mem_cons] at hlook
      have same : query = decodeExcluded nm (f, n) ↔ f = ctor ∧ n = arity := by
        have heq : arity.val = n.val ↔ arity = n :=
          ⟨fun hv => by scalar_tac, congrArg UScalar.val⟩
        simp [query, decodeExcluded, Prod.mk.injEq, (symbol_inj hnm).eq_iff, heq, eq_comm]
      have skip (hno : ¬ query = decodeExcluded nm (f, n)) :
          query ∈ (keys.val.drop (i.val + 1)).map (decodeExcluded nm) ↔ wanted := by
        simpa only [hno, false_or] using hlook
      split
      · rename_i hf
        split
        · rename_i hn
          rw [WP.spec_ok]
          exact ⟨fun _ => hlook.mp (Or.inl (same.mpr ⟨hf, hn⟩)), fun _ => rfl⟩
        · rename_i hn
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have he : next.val = i.val + 1 := by scalar_tac
          exact ⟨by omega, he.symm ▸ skip (fun h => hn (same.mp h).2), by omega⟩
      · rename_i hf
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have he : next.val = i.val + 1 := by scalar_tac
        exact ⟨by omega, he.symm ▸ skip (fun h => hf (same.mp h).1), by omega⟩
    · rename_i hge
      have he : i.val = keys.val.length := by scalar_tac
      rw [WP.spec_ok]
      change false = true ↔ wanted
      simpa only [he, List.drop_length, List.map_nil, List.not_mem_nil, Bool.false_eq_true] using hlook
  · exact ⟨hc, Iff.rfl⟩

private theorem excluded_spec (hnm : Function.Injective nm) (keys : Slice (U32 × Usize))
    (ctor : U32) (arity : Usize) :
    sort_decision.is_excluded keys ctor arity ⦃ b =>
      b = true ↔ (symbol nm ctor, arity.val) ∈ keys.val.map (decodeExcluded nm) ⦄ := by
  unfold sort_decision.is_excluded
  simpa using excluded_loop_spec hnm keys ctor arity 0#usize (by simp)

private theorem ground_spine (t : GTerm) : ∃ f children, t.spine = some (f, children) := by
  induction t with
  | var impossible => exact impossible.elim
  | sym f => exact ⟨f, [], rfl⟩
  | app t u h _ =>
    obtain ⟨f, earlier, he⟩ := h
    exact ⟨f, earlier ++ [u], by simp [Term.spine, he]⟩

private def childCost (children : List GTerm) : Nat := (children.map Term.size).sum

private theorem childCost_append (xs ys : List GTerm) :
    childCost (xs ++ ys) = childCost xs + childCost ys := by
  simp [childCost]

private theorem spine_cost (t : GTerm) {f : Sym} {children : List GTerm}
    (h : t.spine = some (f, children)) : children.length + 1 + childCost children = t.size := by
  induction t generalizing f children with
  | var impossible => exact impossible.elim
  | sym f' =>
      simp only [Term.spine, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | app t u ih _ =>
      obtain ⟨g, xs, hx⟩ := ground_spine t
      simp only [Term.spine, hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := ih hx
      rw [childCost_append, Term.size]
      simp only [List.length_append, List.length_singleton, childCost, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hs ⊢
      omega

private theorem childCost_ge {children : List GTerm} {child : GTerm} (h : child ∈ children) :
    child.size ≤ childCost children :=
  List.single_le_sum (fun x _ => Nat.zero_le x) child.size (List.mem_map_of_mem (f := Term.size) h)

private abbrev ArgumentsAt (nm : Option Nat → Sym) (nodes : List store.Node)
    (raw : List store.TermId) (terms : List GTerm) : Prop :=
  List.Forall₂ (fun i t => GroundAt nm nodes i.val t) raw terms

private structure SpineAt (nm : Option Nat → Sym) (arena : store.Store) (f : Sym)
    (args : List GTerm) (state : store.TermId × store.Store × Vec store.TermId) : Prop where
  inv : Inv state.2.1
  nodes : state.2.1.nodes.val = arena.nodes.val
  position : ∃ source remaining processed,
    GroundAt nm arena.nodes.val state.1.val source ∧ source.spine = some (f, remaining) ∧
    ArgumentsAt nm arena.nodes.val state.2.2.val processed ∧
    processed ++ remaining.reverse = args.reverse ∧
    state.2.1.ticks.val + remaining.length + 1 ≤ arena.ticks.val + args.length + 1

/-- Walking the head spine reads one node per argument and one constructor.
The returned buffer is reversed, as in the Rust traversal. -/
private theorem spine_spec (arena : store.Store) (term : store.TermId)
    {t : GTerm} {f : Sym} {args : List GTerm} (hi : Inv arena)
    (hg : GroundAt nm arena.nodes.val term.val t) (hf : t.spine = some (f, args))
    (hr : Room arena (args.length + 1)) :
    sort_decision.spine arena term ⦃ output out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧ out.ticks.val ≤ arena.ticks.val + args.length + 1 ∧
      ∃ word raw, output = some (word, raw) ∧ symbol nm word = f ∧
        ArgumentsAt nm arena.nodes.val raw.val args.reverse ⦄ := by
  unfold sort_decision.spine sort_decision.spine_loop
  apply loop.spec_decr_nat (fun state : store.TermId × store.Store × Vec store.TermId => state.1.val)
    (SpineAt nm arena f args)
  · rintro ⟨cursor, current, reversed⟩ ⟨hI, hn, source, remaining, processed, hsrc, hs, ha, he, ht⟩
    unfold sort_decision.spine_loop.body
    dsimp only at hI hn hsrc ha ht ⊢
    have hbound : cursor.val < current.nodes.val.length := hn.symm ▸ hsrc.repr.lt
    have hroom : Room current 1 := by unfold Room at hr ⊢; omega
    step with read_spec current cursor hI hbound hroom as ⟨node, next, hnode, hk⟩
    have hnext := hk.nodes.trans hn
    have htime := hk.ticks
    rw [hn] at hnode
    cases hsrc with
    | sym hsymbol =>
      have heNode : node = .Sym _ := Option.some.inj (hnode.symm.trans hsymbol)
      rw [heNode, WP.spec_ok]
      simp only [Term.spine, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨hf', rfl⟩ := hs
      simp only [List.reverse_nil, List.append_nil] at he
      simp only [List.length_nil, Nat.add_zero] at ht
      refine ⟨hk.inv, hnext, ?_, _, _, rfl, hf', he ▸ ha⟩
      change next.ticks.val ≤ arena.ticks.val + args.length + 1
      omega
    | @app _ head tail x y happ hx hy =>
      have heNode : node = .App head tail := Option.some.inj (hnode.symm.trans happ)
      rw [heNode]
      obtain ⟨f', earlier, hearliest⟩ := ground_spine x
      simp only [Term.spine, hearliest, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hlen := congrArg List.length he
      simp only [List.length_append, List.length_reverse, List.length_singleton] at hlen
      have hal := ha.length_eq
      have hspace : reversed.val.length < Usize.max := by unfold Room at hr; omega
      step with Vec.push_spec reversed tail hspace as ⟨more, hmore⟩
      have hparent : head.val < cursor.val := by
        have h := hI.shape.fits cursor.val (.App head tail) (hn.symm ▸ happ)
        exact h.1
      refine ⟨⟨hk.inv, hnext, x, earlier, processed ++ [y], hx, hearliest, ?_, ?_, ?_⟩, hparent⟩
      · rw [hmore]
        exact List.rel_append ha (.cons hy .nil)
      · simpa only [List.reverse_append, List.reverse_singleton, List.append_assoc] using he
      · simp only [List.length_append, List.length_singleton] at ht
        change next.ticks.val + earlier.length + 1 ≤ arena.ticks.val + args.length + 1
        omega
  · exact ⟨hi, rfl, t, args, [], hg, hf, .nil, rfl, Nat.le_refl _⟩

private structure VisitPost (arena out : store.Store) (budget : Nat) (holds : Prop) (b : Bool) : Prop where
  inv : Inv out
  nodes : out.nodes.val = arena.nodes.val
  cost : out.ticks.val ≤ arena.ticks.val + budget
  correct : b = true ↔ holds

private def MemberBelow (nm : Option Nat → Sym) (sorts : Slice sort_decision.Declaration)
    (S : Sorts) (limit : Nat) : Prop :=
  ∀ (arena : store.Store) (key : U32) (term : store.TermId) (g : GTerm),
    g.size < limit → Inv arena → GroundAt nm arena.nodes.val term.val g → Room arena g.size →
      sort_decision.member arena sorts key term ⦃ b out =>
        VisitPost arena out g.size (S.Mem (symbol nm key) g) b ⦄

private theorem argument_at {nodes : List store.Node} {raw : List store.TermId}
    {args : List GTerm} (h : ArgumentsAt nm nodes raw args) {i : Nat}
    (hi : i < raw.length) (hj : i < args.length) :
    GroundAt nm nodes raw[i].val args[i] := by
  simpa only [List.get_eq_getElem] using List.Forall₂.get h hi hj

private theorem default_children_spec {sorts : Slice sort_decision.Declaration}
    {S : Sorts} {limit : Nat} (check : MemberBelow nm sorts S limit)
    (arena : store.Store) (raw : Slice store.TermId) (args : List GTerm)
    (key : U32) (remaining : Usize) (hi : Inv arena)
    (hargs : ArgumentsAt nm arena.nodes.val raw.val args)
    (hsizes : ∀ a ∈ args, a.size < limit)
    (hremaining : remaining.val ≤ args.length)
    (hr : Room arena (childCost (args.take remaining.val))) :
    sort_decision.default_children arena sorts raw key remaining ⦃ b out =>
      VisitPost arena out (childCost (args.take remaining.val))
        (∀ t ∈ args.take remaining.val, S.Mem (symbol nm key) t) b ⦄ := by
  unfold sort_decision.default_children
  split
  · rename_i hz
    subst remaining
    rw [WP.spec_ok]
    exact ⟨hi, rfl, Nat.le_add_right _ _, by simp⟩
  · rename_i hnonzero
    have hpositive : 0 < remaining.val := by scalar_tac
    step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
    have hn : next.val + 1 = remaining.val := by scalar_tac
    have ha : next.val < args.length := by omega
    have hiRaw : next.val < raw.val.length := hargs.length_eq ▸ ha
    step with Slice.index_usize_spec raw next hiRaw as ⟨term, hterm⟩
    let child := args[next.val]
    have hchild : GroundAt nm arena.nodes.val term.val child := hterm ▸ argument_at hargs hiRaw ha
    have hlt : child.size < limit := hsizes _ (List.getElem_mem ha)
    have htake : args.take remaining.val = args.take next.val ++ [child] := by
      rw [← hn, List.take_succ_eq_append_getElem ha]
    have hsum : childCost (args.take remaining.val) =
        childCost (args.take next.val) + child.size := by
      rw [htake, childCost_append]
      rfl
    have hrChild : Room arena child.size := hr.mono (by omega)
    have hall : (∀ t ∈ args.take remaining.val, S.Mem (symbol nm key) t) ↔
        S.Mem (symbol nm key) child ∧ (∀ t ∈ args.take next.val, S.Mem (symbol nm key) t) := by
      rw [htake]
      constructor
      · intro h
        exact ⟨h _ (by simp), fun t ht => h t (List.mem_append_left _ ht)⟩
      · rintro ⟨hc, hs⟩ t ht
        rw [List.mem_append, List.mem_singleton] at ht
        exact ht.elim (hs t) (fun e => e ▸ hc)
    step with check arena key term child hlt hi hchild hrChild as ⟨b, a1, hchildResult⟩
    have ht := hchildResult.cost
    dsimp only [child] at ht hsum
    cases b with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hchildResult.inv, hchildResult.nodes, by omega,
        ⟨by simp, fun h => by simpa using hchildResult.correct.mpr (hall.mp h).1⟩⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      have hra : Room a1 (childCost (args.take next.val)) := by unfold Room at hr ⊢; omega
      refine WP.spec_mono (default_children_spec check a1 raw args key next hchildResult.inv
        (hchildResult.nodes.symm ▸ hargs) hsizes (by omega) hra) ?_
      rintro ⟨result, out⟩ h
      have htime := h.cost
      refine ⟨h.inv, h.nodes.trans hchildResult.nodes, by omega, ?_⟩
      exact h.correct.trans ⟨fun tail => hall.mpr ⟨hchildResult.correct.mp rfl, tail⟩,
        fun all => (hall.mp all).2⟩
termination_by remaining.val
decreasing_by omega

private def Required (nm : Option Nat → Sym) (S : Sorts) (req : Option U32) (t : GTerm) : Prop :=
  ∀ w, req = some w → S.Mem (symbol nm w) t

private theorem check_requirement_spec {sorts : Slice sort_decision.Declaration}
    {S : Sorts} {limit : Nat} (check : MemberBelow nm sorts S limit)
    (arena : store.Store) (req : Option U32) (term : store.TermId) (t : GTerm)
    (ht : t.size < limit) (hi : Inv arena) (hg : GroundAt nm arena.nodes.val term.val t)
    (hr : Room arena t.size) :
    sort_decision.check_requirement arena sorts req term ⦃ b out =>
      VisitPost arena out t.size (Required nm S req t) b ⦄ := by
  unfold sort_decision.check_requirement
  cases req with
  | none =>
    rw [WP.spec_ok]
    exact ⟨hi, rfl, Nat.le_add_right _ _, by simp [Required]⟩
  | some w =>
    refine WP.spec_mono (check arena w term t ht hi hg hr) ?_
    rintro ⟨b, out⟩ h
    exact ⟨h.inv, h.nodes, h.cost, by simpa [Required] using h.correct⟩

private def ChecksFrom (nm : Option Nat → Sym) (S : Sorts) (args : List GTerm)
    (req : List (Option U32)) (start : Nat) : Prop :=
  ∀ i, start ≤ i → ∀ w t, req[i]? = some (some w) → args[i]? = some t →
    S.Mem (symbol nm w) t

private theorem checks_step {S : Sorts} {args : List GTerm} {req : List (Option U32)}
    {i : Nat} (ha : i < args.length) (hr : i < req.length) :
    ChecksFrom nm S args req i ↔
      Required nm S req[i] args[i] ∧ ChecksFrom nm S args req (i + 1) := by
  constructor
  · intro h
    exact ⟨fun w hw => h i (Nat.le_refl _) w _ (by rw [List.getElem?_eq_getElem hr, hw])
      (List.getElem?_eq_getElem ha), fun j hj => h j (by omega)⟩
  · rintro ⟨hh, ht⟩ j hj w t hw hg
    by_cases he : j = i
    · subst j
      rw [List.getElem?_eq_getElem hr, Option.some.injEq] at hw
      rw [List.getElem?_eq_getElem ha, Option.some.injEq] at hg
      exact hg ▸ hh w hw
    · exact ht j (by omega) w t hw hg

private theorem explicit_children_spec {sorts : Slice sort_decision.Declaration}
    {S : Sorts} {limit : Nat} (check : MemberBelow nm sorts S limit)
    (arena : store.Store) (raw : Slice store.TermId) (args : List GTerm)
    (req : Slice (Option U32)) (index : Usize) (hi : Inv arena)
    (hargs : ArgumentsAt nm arena.nodes.val raw.val args.reverse)
    (hsizes : ∀ a ∈ args, a.size < limit)
    (hreq : req.val.length = args.length)
    (hr : Room arena (childCost (args.drop index.val))) :
    sort_decision.explicit_children arena sorts raw req index ⦃ b out =>
      VisitPost arena out (childCost (args.drop index.val))
        (ChecksFrom nm S args req.val index.val) b ⦄ := by
  unfold sort_decision.explicit_children
  dsimp only
  have hraw : raw.val.length = args.length := by simpa using hargs.length_eq
  split
  · rename_i hend
    have hle : req.val.length ≤ index.val := by rw [hreq, ← hraw]; scalar_tac
    rw [WP.spec_ok]
    refine ⟨hi, rfl, Nat.le_add_right _ _, ⟨?_, fun _ => rfl⟩⟩
    intro _ i hidx w t hw ht
    rw [List.getElem?_eq_none (hle.trans hidx)] at hw
    contradiction
  · rename_i hmore
    have hb : index.val < raw.val.length := by scalar_tac
    have hiArgs : index.val < args.length := hraw ▸ hb
    have hiReq : index.val < req.val.length := hreq.symm ▸ hiArgs
    step with Slice.index_usize_spec req index hiReq as ⟨requirement, hrequirement⟩
    step with Usize.sub_spec (x := raw.len) (y := 1#usize) (by scalar_tac) as ⟨last, hlast⟩
    have hlast' : last.val + 1 = raw.val.length := by scalar_tac
    step with Usize.sub_spec (x := last) (y := index) (by scalar_tac) as ⟨other, hother⟩
    have hreverse : other.val + index.val + 1 = args.length := by scalar_tac
    have hj : other.val < raw.val.length := by omega
    have hargRev : other.val < args.reverse.length := by simp; omega
    step with Slice.index_usize_spec raw other hj as ⟨term, hterm⟩
    have hc := argument_at hargs hj hargRev
    have hrepr : GroundAt nm arena.nodes.val term.val args[index.val] := by
      have h := List.getElem?_reverse' (l := args) hreverse
      rw [List.getElem?_eq_getElem hargRev, List.getElem?_eq_getElem hiArgs, Option.some.injEq] at h
      rw [← h, hterm]
      exact hc
    have hsize := hsizes _ (List.getElem_mem hiArgs)
    have hsum : childCost (args.drop index.val) =
        args[index.val].size + childCost (args.drop (index.val + 1)) := by
      rw [List.drop_eq_getElem_cons hiArgs]
      rfl
    have hrChild : Room arena args[index.val].size := hr.mono (by omega)
    step with check_requirement_spec check arena requirement term args[index.val] hsize hi hrepr hrChild
      as ⟨b, a1, hvisit⟩
    have ht := hvisit.cost
    have hspec := checks_step (nm := nm) (S := S) hiArgs hiReq
    rw [← hrequirement] at hspec
    cases b with
    | false =>
      rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
      exact ⟨hvisit.inv, hvisit.nodes, by omega,
        ⟨by simp, fun h => by simpa using hvisit.correct.mpr (hspec.mp h).1⟩⟩
    | true =>
      rw [ite_eq_left (rfl : (true : Bool) = true)]
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have hn : next.val = index.val + 1 := by scalar_tac
      have hra : Room a1 (childCost (args.drop next.val)) := by
        rw [hn]
        unfold Room at hr ⊢
        omega
      refine WP.spec_mono (explicit_children_spec check a1 raw args req next hvisit.inv
        (hvisit.nodes.symm ▸ hargs) hsizes hreq hra) ?_
      rintro ⟨r, out⟩ h
      have htime := h.cost
      rw [hn] at htime
      refine ⟨h.inv, h.nodes.trans hvisit.nodes, by omega, ?_⟩
      exact h.correct.trans (by rw [hn]; exact ⟨fun tail => hspec.mpr ⟨hvisit.correct.mp rfl, tail⟩,
        fun all => (hspec.mp all).2⟩)
termination_by args.length - index.val
decreasing_by omega

private def ExplicitRule (S : Sorts) (args : List GTerm) (req : List (Option Name)) : Prop :=
  ∀ (i : Nat) (key : Name) (child : GTerm),
    req[i]? = some (some key) → args[i]? = some child → S.Mem key child

private def DefaultRule (S : Sorts) (args : List GTerm) (req : Option Name) : Prop :=
  ∀ key child, req = some key → child ∈ args → S.Mem key child

private def SortRule (S : Sorts) (d : SortDef) (ctor : Sym) (args : List GTerm) : Prop :=
  match d.caseOf ctor args.length with
  | some req => ExplicitRule S args req
  | none =>
    match d.rest with
    | none => False
    | some (excluded, req) => (ctor, args.length) ∉ excluded ∧ DefaultRule S args req

private theorem mem_iff_rule {S : Sorts} {key : Name} {d : SortDef} {t : GTerm}
    {ctor : Sym} {args : List GTerm}
    (hd : S.lookup key = some d) (hs : t.spine = some (ctor, args)) :
    S.Mem key t ↔ SortRule S d ctor args := by
  constructor
  · intro h
    cases h with
    | case hdecl hspine hcase hargs =>
      rw [hd] at hdecl
      rw [hs] at hspine
      cases hdecl
      cases hspine
      simpa only [SortRule, hcase, ExplicitRule] using hargs
    | rest hdecl hspine hcase hrest hexcluded hargs =>
      rw [hd] at hdecl
      rw [hs] at hspine
      cases hdecl
      cases hspine
      simp only [SortRule, hcase, hrest]
      exact ⟨hexcluded, hargs⟩
  · unfold SortRule
    split
    · rename_i requirements hcase
      exact .case hd hs hcase
    · rename_i hcase
      split
      · exact False.elim
      · rename_i excluded req hrest
        rintro ⟨he, ha⟩
        exact .rest hd hs hcase hrest he ha

private theorem checks_source_iff (S : Sorts) (args : List GTerm) (req : List (Option U32)) :
    ChecksFrom nm S args req 0 ↔ ExplicitRule S args (req.map (Option.map (symbol nm))) := by
  constructor
  · intro h i key child hk hc
    rw [List.getElem?_map] at hk
    cases he : req[i]? with
    | none => simp [he] at hk
    | some option =>
      cases option with
      | none => simp [he] at hk
      | some w =>
        have heq : symbol nm w = key := by simpa [he] using hk
        exact heq ▸ h i (Nat.zero_le _) w child he hc
  · intro h i _ w child hk hc
    exact h i (symbol nm w) child (by simp [List.getElem?_map, hk]) hc

private theorem member_spec (hnm : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (key : U32) (term : store.TermId)
    (g : GTerm) (hi : Inv arena) (hS : SortsAt nm sorts S)
    (hg : GroundAt nm arena.nodes.val term.val g) (hr : Room arena g.size) :
    sort_decision.member arena sorts key term ⦃ b out =>
      VisitPost arena out g.size (S.Mem (symbol nm key) g) b ⦄ := by
  unfold sort_decision.member
  step with declaration_spec hnm sorts S hS key as ⟨decl, hd⟩
  cases decl with
  | none =>
    rw [WP.spec_ok]
    refine ⟨hi, rfl, Nat.le_add_right _ _, ⟨by simp, ?_⟩⟩
    intro hm
    cases hm with
    | case ho => rw [← hd] at ho; cases ho
    | rest ho => rw [← hd] at ho; cases ho
  | some decl =>
    obtain ⟨ctor, args, hs⟩ := ground_spine g
    have hcost := spine_cost g hs
    have hroomSpine := hr.mono (by omega : args.length + 1 ≤ g.size)
    step with spine_spec arena term hi hg hs hroomSpine
      as ⟨result, a1, hI, hn, ht, word, raw, hres, hword, ha⟩
    subst result
    have hRule := mem_iff_rule hd.symm hs
    have hl : raw.val.length = args.length := by simpa using ha.length_eq
    have hnLen : raw.len.val = args.length := by scalar_tac
    have har : ArgumentsAt nm a1.nodes.val raw.deref.val args.reverse := by
      rw [hn]
      simpa [Vec.deref] using ha
    have hsizes (a : GTerm) (hmem : a ∈ args) : a.size < g.size := by
      have := childCost_ge hmem
      omega
    have hroomChildren : Room a1 (childCost args) := by
      unfold Room at hr ⊢
      omega
    have hcheck : MemberBelow nm sorts S g.size := by
      intro current required child small hsmall hI' hg' hr'
      exact member_spec hnm current sorts S required child small hI' hS hg' hr'
    have hcases :
        decl.cases.deref.val.map (decodeCase nm) = (decodeDeclaration nm decl).2.cases := by
      simp [Vec.deref, decodeDeclaration]
    step with case_of_spec hnm decl.cases.deref word raw.len (decodeDeclaration nm decl).2 hcases
      as ⟨explicit, hcase, harity⟩
    rw [hword, hnLen] at hcase
    cases explicit with
    | none =>
      cases hdefault : decl.default with
      | none =>
        rw [WP.spec_ok]
        refine ⟨hI, hn, by omega, ?_⟩
        rw [hRule, SortRule, ← hcase]
        simp [decodeDeclaration, hdefault]
      | some d =>
        step with excluded_spec hnm d.excluded.deref word raw.len as ⟨blocked, hblocked⟩
        rw [hword, hnLen] at hblocked
        have hrest : (decodeDeclaration nm decl).2.rest = some (decodeDefault nm d) := by
          simp [decodeDeclaration, hdefault]
        cases blocked with
        | true =>
          rw [ite_eq_left (rfl : (true : Bool) = true), WP.spec_ok]
          refine ⟨hI, hn, by omega, ?_⟩
          have hb : (ctor, args.length) ∈ d.excluded.val.map (decodeExcluded nm) := by
            simpa [Vec.deref] using hblocked.mp rfl
          rw [hRule]
          simp [SortRule, ← hcase, hrest, decodeDefault, hb]
        | false =>
          rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
          have hb : (ctor, args.length) ∉ d.excluded.val.map (decodeExcluded nm) := by
            intro hmem
            have hb := hblocked.mpr (by simpa [Vec.deref] using hmem)
            contradiction
          cases childSort : d.child_sort with
          | none =>
            rw [WP.spec_ok]
            refine ⟨hI, hn, by omega, ?_⟩
            rw [hRule]
            simp [SortRule, ← hcase, hrest, decodeDefault, hb, childSort, DefaultRule]
          | some required =>
            have hsizes' : ∀ a ∈ args.reverse, a.size < g.size := by simpa using hsizes
            have htake : args.reverse.take raw.len.val = args.reverse := by
              rw [hnLen, ← List.length_reverse]
              exact List.take_length
            have hbudget : childCost (args.reverse.take raw.len.val) = childCost args := by
              rw [htake]
              simp [childCost, List.map_reverse, List.sum_reverse]
            have hremainder : raw.len.val ≤ args.reverse.length := by simp [hnLen]
            refine WP.spec_mono
              (default_children_spec hcheck a1 raw.deref args.reverse required raw.len hI
                har hsizes' hremainder (hbudget ▸ hroomChildren)) ?_
            rintro ⟨b, out⟩ h
            have hout := h.cost
            rw [hbudget] at hout
            refine ⟨h.inv, h.nodes.trans hn, by omega, ?_⟩
            rw [h.correct, hRule, htake]
            simp [SortRule, ← hcase, hrest, decodeDefault, hb, childSort, DefaultRule]
            constructor
            · intro h key child hkey hchild
              subst key
              exact h child hchild
            · intro h child hchild
              exact h _ child rfl hchild
    | some explicit =>
      have hlen : explicit.children.deref.val.length = args.length := by
        simpa [Vec.deref, hnLen] using harity explicit rfl
      refine WP.spec_mono
        (explicit_children_spec hcheck a1 raw.deref args explicit.children.deref 0#usize hI
          har hsizes hlen (by simpa using hroomChildren)) ?_
      rintro ⟨b, out⟩ h
      have hout : out.ticks.val ≤ a1.ticks.val + childCost args := h.cost
      refine ⟨h.inv, h.nodes.trans hn, by omega, ?_⟩
      rw [h.correct, hRule]
      simpa [SortRule, ← hcase, decodeCase, Vec.deref] using
        (checks_source_iff (nm := nm) S args explicit.children.val)
termination_by g.size
decreasing_by exact hsmall

/-- A native rejection is reserved for handles without a ground denotation.
A native Boolean result decides the specified property of that denotation. -/
def DecisionAt (nm : Option Nat → Sym) (arena : store.Store) (term : store.TermId)
    (property : GTerm → Prop) : sort_decision.GroundDecision → Prop
  | .InvalidTerm => ¬ ∃ g, GroundAt nm arena.nodes.val term.val g
  | .Decided b => ∃ g, GroundAt nm arena.nodes.val term.val g ∧ (b = true ↔ property g)

/-- The bound on ground membership includes validation and one traversal of
the represented term, including its constructor spine and checked children. -/
def containsBudget (arena : store.Store) (sizeBound : Nat) : Nat :=
  validationBudget arena.nodes.val.length + sizeBound

/-- Constraint inspection needs at most three arena reads and one equality
test in addition to validation and sort membership. -/
def holdsBudget (arena : store.Store) (sizeBound : Nat) : Nat :=
  containsBudget arena sizeBound + 4

theorem contains_spec (hnm : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (key : U32) (term : store.TermId)
    (sizeBound : Nat) (hi : Inv arena) (hS : SortsAt nm sorts S)
    (hsize : ∀ g, GroundAt nm arena.nodes.val term.val g → g.size ≤ sizeBound)
    (hr : Room arena (containsBudget arena sizeBound)) :
    sort_decision.contains arena sorts key term ⦃ result out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + containsBudget arena sizeBound ∧
        DecisionAt nm arena term (S.Mem (symbol nm key)) result ⦄ := by
  unfold sort_decision.contains
  unfold containsBudget at hr ⊢
  step with valid_ground_spec (nm := nm) arena term hi (hr.mono (by omega))
    as ⟨valid, a1, hI, hn, ht, hv⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hI, hn, by omega, fun h => by simpa using hv.mpr h⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    obtain ⟨g, hg⟩ := hv.mp rfl
    have hb := hsize g hg
    have hroom : Room a1 g.size := by unfold Room at hr ⊢; omega
    step with member_spec hnm a1 sorts S key term g hI hS (hn.symm ▸ hg) hroom
      as ⟨b, out, h⟩
    have hcost := h.cost
    exact ⟨h.inv, h.nodes.trans hn, by omega, g, hg, h.correct⟩

private theorem ground_equality (hnm : Function.Injective nm) {arena : store.Store}
    (hi : Inv arena) {left right : store.TermId} {l r : GTerm}
    (hl : GroundAt nm arena.nodes.val left.val l) (hr : GroundAt nm arena.nodes.val right.val r) :
    left.val = right.val ↔ l = r := by
  constructor
  · intro he
    exact hl.unique (he.symm ▸ hr)
  · intro he
    subst r
    exact Repr.inj hnm hi.nodesOK hl.repr hr.repr

theorem holds_spec (hnm : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (neCode : U32) (term : store.TermId)
    (sizeBound : Nat) (hi : Inv arena) (hS : SortsAt nm sorts S)
    (hneCode : symbol nm neCode = neSym)
    (hsize : ∀ g, GroundAt nm arena.nodes.val term.val g → g.size ≤ sizeBound)
    (hr : Room arena (holdsBudget arena sizeBound)) :
    sort_decision.holds arena sorts neCode term ⦃ result out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + holdsBudget arena sizeBound ∧
        DecisionAt nm arena term S.Holds result ⦄ := by
  unfold sort_decision.holds
  unfold holdsBudget containsBudget at hr ⊢
  step with valid_ground_spec (nm := nm) arena term hi (hr.mono (by omega))
    as ⟨valid, a1, hI, hn, ht, hv⟩
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    exact ⟨hI, hn, by omega, fun h => by simpa using hv.mpr h⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    obtain ⟨g, hg⟩ := hv.mp rfl
    have hterm : term.val < a1.nodes.val.length := hn.symm ▸ hg.repr.lt
    have hRoom1 : Room a1 1 := by unfold Room at hr ⊢; omega
    have hg' := hg
    have hbound := hsize g hg
    step with read_spec a1 term hI hterm hRoom1 as ⟨outer, a2, ho, h2⟩
    have hn2 := h2.nodes.trans hn
    have ht2 := h2.ticks
    rw [hn] at ho
    cases hg with
    | sym hsym =>
      have he := Option.some.inj (ho.symm.trans hsym)
      rw [he, WP.spec_ok]
      exact ⟨h2.inv, hn2, by omega, _, hg', by simp [Sorts.Holds]⟩
    | @app _ head right hd rd happ hhead hright =>
      have he := Option.some.inj (ho.symm.trans happ)
      rw [he]
      have hh : head.val < a2.nodes.val.length := hn2.symm ▸ hhead.repr.lt
      have hRoom2 : Room a2 1 := by unfold Room at hr ⊢; omega
      step with read_spec a2 head h2.inv hh hRoom2 as ⟨inner, a3, hInner, h3⟩
      have hn3 := h3.nodes.trans hn2
      have ht3 := h3.ticks
      rw [hn2] at hInner
      cases hhead with
      | sym hsym =>
        have he := Option.some.inj (hInner.symm.trans hsym)
        rw [he]
        simp only [Term.size] at hbound
        have hRoom3 : Room a3 rd.size := by unfold Room at hr ⊢; omega
        step with member_spec hnm a3 sorts S _ right rd h3.inv hS
          (hn3.symm ▸ hright) hRoom3 as ⟨b, out, h⟩
        have hcost := h.cost
        exact ⟨h.inv, h.nodes.trans hn3, by omega, _, hg', h.correct⟩
      | @app _ operator left od ld happ hoperator hleft =>
        have he := Option.some.inj (hInner.symm.trans happ)
        rw [he]
        have hOp : operator.val < a3.nodes.val.length := hn3.symm ▸ hoperator.repr.lt
        have hRoom3 : Room a3 1 := by unfold Room at hr ⊢; omega
        step with read_spec a3 operator h3.inv hOp hRoom3 as ⟨op, a4, hop, h4⟩
        have hn4 := h4.nodes.trans hn3
        have ht4 := h4.ticks
        rw [hn3] at hop
        cases hoperator with
        | @sym _ word hsym =>
          have he := Option.some.inj (hop.symm.trans hsym)
          rw [he]
          change WP.spec (if word = neCode then do
            let (same, next) ← store.Store.same a4 left right
            ok (sort_decision.GroundDecision.Decided (!same), next)
          else ok (sort_decision.GroundDecision.Decided false, a4)) _
          split
          · rename_i hcode
            have hr4 : Room a4 1 := by unfold Room at hr ⊢; omega
            step with same_spec a4 left right h4.inv hr4 as ⟨same, out, hsame, h5⟩
            have ht5 := h5.ticks
            have hld := ground_equality hnm hi hleft hright
            have hsym' : nm (some word.val) = neSym := hcode ▸ hneCode
            exact ⟨h5.inv, h5.nodes.trans hn4, by omega, _, hg',
              by simp [Sorts.Holds, hsym', hsame, hld]⟩
          · rename_i hcode
            rw [WP.spec_ok]
            have hsym' : nm (some word.val) ≠ neSym :=
              fun h => hcode ((symbol_inj hnm) (h.trans hneCode.symm))
            exact ⟨h4.inv, hn4, by omega, _, hg', by simp [Sorts.Holds, hsym']⟩
        | app happ _ _ =>
          have he := Option.some.inj (hop.symm.trans happ)
          rw [he, WP.spec_ok]
          exact ⟨h4.inv, hn4, by omega, _, hg', by simp [Sorts.Holds]⟩

private theorem decision_on_ground {arena : store.Store} {term : store.TermId}
    {g : GTerm} {property : GTerm → Prop} {result : sort_decision.GroundDecision}
    (hg : GroundAt nm arena.nodes.val term.val g) (h : DecisionAt nm arena term property result) :
    ∃ b, result = .Decided b ∧ (b = true ↔ property g) := by
  cases result with
  | InvalidTerm => exact (h ⟨g, hg⟩).elim
  | Decided b =>
    obtain ⟨other, ho, hb⟩ := h
    exact ⟨b, rfl, ho.unique hg ▸ hb⟩

/-- Ground membership returns a decision for the certified source term. -/
theorem contains_ground_spec (hnm : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (key : U32) (term : store.TermId)
    (g : GTerm) (hi : Inv arena) (hS : SortsAt nm sorts S)
    (hg : GroundAt nm arena.nodes.val term.val g) (hr : Room arena (containsBudget arena g.size)) :
    sort_decision.contains arena sorts key term ⦃ result out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + containsBudget arena g.size ∧
        ∃ b, result = .Decided b ∧ (b = true ↔ S.Mem (nm (some key.val)) g) ⦄ := by
  have hsize : ∀ t, GroundAt nm arena.nodes.val term.val t → t.size ≤ g.size := fun _ h =>
    Nat.le_of_eq (congrArg Term.size (h.unique hg))
  refine WP.spec_mono (contains_spec hnm arena sorts S key term g.size hi hS hsize hr) ?_
  rintro ⟨result, out⟩ ⟨hI, hn, ht, hd⟩
  exact ⟨hI, hn, ht, decision_on_ground hg hd⟩

/-- Ground constraint evaluation decides the source sort or disequality
constraint under the represented declaration table. -/
theorem holds_ground_spec (hnm : Function.Injective nm) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (S : Sorts) (neCode : U32) (term : store.TermId)
    (g : GTerm) (hi : Inv arena) (hS : SortsAt nm sorts S) (hneCode : nm (some neCode.val) = neSym)
    (hg : GroundAt nm arena.nodes.val term.val g) (hr : Room arena (holdsBudget arena g.size)) :
    sort_decision.holds arena sorts neCode term ⦃ result out =>
      Inv out ∧ out.nodes.val = arena.nodes.val ∧
        out.ticks.val ≤ arena.ticks.val + holdsBudget arena g.size ∧
        ∃ b, result = .Decided b ∧ (b = true ↔ S.Holds g) ⦄ := by
  have hsize : ∀ t, GroundAt nm arena.nodes.val term.val t → t.size ≤ g.size := fun _ h =>
    Nat.le_of_eq (congrArg Term.size (h.unique hg))
  refine WP.spec_mono (holds_spec hnm arena sorts S neCode term g.size hi hS hneCode hsize hr) ?_
  rintro ⟨result, out⟩ ⟨hI, hn, ht, hd⟩
  exact ⟨hI, hn, ht, decision_on_ground hg hd⟩

end RwLogVerified.SortDecision
