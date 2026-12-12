import RwLogVerified.DirectTerm.Model

/-! A finite expansion rank for every held term view. The rank proves that
application edges and delayed binding hops are acyclic. The separate
occurs memo accounting can therefore charge distinct view keys. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std rwlog_certificate.rwlog_term RwLog

inductive Expansion (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (env : Slots) :
    Pat → Pat → Nat → Prop where
  | free {x : Nat} : slot env x = none → Expansion nodes symbol width env (.var x) (.var x) 1
  | bound {x : Nat} {rhs : View} {t out : Pat} {rank : Nat} :
      slot env x = some rhs → TermAt nodes symbol width rhs t →
      Expansion nodes symbol width env t out rank →
      Expansion nodes symbol width env (.var x) out (rank + 1)
  | atom (s : Sym) : Expansion nodes symbol width env (.sym s) (.sym s) 1
  | app {l r a b : Pat} {i j : Nat} :
      Expansion nodes symbol width env l a i → Expansion nodes symbol width env r b j →
      Expansion nodes symbol width env (.app l r) (.app a b) (i + j + 1)

def RankedEnv (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (env : Slots)
    (θ : Nat → Pat) : Prop :=
  ∀ x, ∃ rank, Expansion nodes symbol width env (.var x) (θ x) rank

theorem RankedEnv.empty {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    (unbound : ∀ x, slot env x = none) : RankedEnv nodes symbol width env RwLog.Term.var :=
  fun x => ⟨1, .free (unbound x)⟩

theorem RankedEnv.expand {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {θ : Nat → Pat} (envRank : RankedEnv nodes symbol width env θ) (term : Pat) :
    ∃ rank, Expansion nodes symbol width env term (term.bind θ) rank := by
  induction term with
  | var x => exact envRank x
  | sym s => exact ⟨1, .atom s⟩
  | app _ _ hl hr =>
    obtain ⟨i, l⟩ := hl
    obtain ⟨j, r⟩ := hr
    exact ⟨i + j + 1, .app l r⟩

theorem Expansion.unique {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {t a b : Pat} {i j : Nat} (first : Expansion nodes symbol width env t a i)
    (second : Expansion nodes symbol width env t b j) : a = b ∧ i = j := by
  induction first generalizing b j with
  | free free =>
    cases second with
    | free => exact ⟨rfl, rfl⟩
    | bound stored _ _ => rw [free] at stored; contradiction
  | bound stored decoded _ ih =>
    cases second with
    | free free => rw [free] at stored; contradiction
    | bound stored' decoded' body =>
      obtain rfl := Option.some.inj (stored.symm.trans stored')
      obtain rfl := term_unique decoded decoded'
      obtain ⟨rfl, rfl⟩ := ih body
      exact ⟨rfl, rfl⟩
  | atom =>
    cases second
    exact ⟨rfl, rfl⟩
  | app _ _ ihl ihr =>
    cases second with
    | app otherL otherR =>
      obtain ⟨rfl, rfl⟩ := ihl otherL
      obtain ⟨rfl, rfl⟩ := ihr otherR
      exact ⟨rfl, rfl⟩

theorem binding_slot_set (env : Slots) (x : Nat) (rhs : View) (i : Nat) (inside : x < env.length) :
    slot (env.set x (some rhs)) i = if i = x then some rhs else slot env i := by
  by_cases same : i = x
  · subst i
    simp [slot, inside]
  · simp [slot, List.getElem?_set_ne, same, Ne.symm same]

private theorem Expansion.avoid_insert {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {term out : Pat} {rank x : Nat} {rhs : View} (expansion : Expansion nodes symbol width env term out rank)
    (inside : x < env.length) (fresh : slot env x = none) (absent : x ∉ out.vars) :
    Expansion nodes symbol width (env.set x (some rhs)) term out rank := by
  induction expansion with
  | @free y unused =>
    have distinct : y ≠ x := by
      intro same
      subst y
      exact absent (by simp [Term.vars])
    exact .free (by rw [binding_slot_set env x rhs y inside, ite_eq_right distinct]; exact unused)
  | @bound y other pending out rank stored decoded _ ih =>
    have distinct : y ≠ x := by
      intro same
      subst y
      rw [fresh] at stored
      contradiction
    exact .bound (by rw [binding_slot_set env x rhs y inside, ite_eq_right distinct]; exact stored) decoded (ih absent)
  | atom s => exact .atom s
  | app _ _ left right =>
    simp only [Term.vars, List.mem_append, not_or] at absent
    exact .app (left absent.1) (right absent.2)

private theorem Expansion.insert {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {term out input normalized : Pat} {rank rhsRank x : Nat} {rhs : View}
    (expansion : Expansion nodes symbol width env term out rank)
    (inside : x < env.length) (fresh : slot env x = none)
    (decoded : TermAt nodes symbol width rhs input)
    (replacement : Expansion nodes symbol width (env.set x (some rhs)) input normalized rhsRank) :
    ∃ next, Expansion nodes symbol width (env.set x (some rhs)) term
      (out.bind (Term.single x normalized)) next := by
  induction expansion with
  | @free y unused =>
    by_cases same : y = x
    · subst y
      simp only [Term.bind_var, Term.single]
      exact ⟨rhsRank + 1, .bound (by simp [binding_slot_set env x rhs x inside]) decoded replacement⟩
    · simp only [Term.bind_var, Term.single, ite_eq_right same]
      exact ⟨1, .free (by rw [binding_slot_set env x rhs y inside, ite_eq_right same]; exact unused)⟩
  | @bound y other pending out rank stored original _ ih =>
    have distinct : y ≠ x := by
      intro same
      subst y
      rw [fresh] at stored
      contradiction
    obtain ⟨next, known⟩ := ih
    exact ⟨next + 1, .bound (by rw [binding_slot_set env x rhs y inside, ite_eq_right distinct]; exact stored) original known⟩
  | atom s => exact ⟨1, .atom s⟩
  | app _ _ left right =>
    obtain ⟨i, l⟩ := left
    obtain ⟨j, r⟩ := right
    exact ⟨i + j + 1, .app l r⟩

theorem RankedEnv.insert {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {env : Slots}
    {θ : Nat → Pat} (ranked : RankedEnv nodes symbol width env θ)
    {x : Nat} {rhs : View} {input : Pat} (inside : x < env.length) (fresh : slot env x = none)
    (decoded : TermAt nodes symbol width rhs input) (absent : x ∉ (input.bind θ).vars) :
    RankedEnv nodes symbol width (env.set x (some rhs)) (fun y => (θ y).bind (Term.single x (input.bind θ))) := by
  intro y
  obtain ⟨_, current⟩ := ranked y
  obtain ⟨_, value⟩ := ranked.expand input
  exact current.insert inside fresh decoded (value.avoid_insert inside fresh absent)

def ViewRank (nodes : Slice Node) (symbol : Nat → Sym) (bindings : Slice (Option View))
    (v : View) (rank : Nat) : Prop :=
  ∃ term out, TermAt nodes symbol bindings.val.length v term ∧
    Expansion nodes symbol bindings.val.length bindings.val term out rank

theorem ranked_views {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {θ : Nat → Pat} (ranked : RankedEnv nodes symbol bindings.val.length bindings.val θ) :
    ∃ rank : View → Nat, ∀ v, (∃ term, TermAt nodes symbol bindings.val.length v term) →
      ViewRank nodes symbol bindings v (rank v) := by
  classical
  have existsRank : ∀ v, (∃ term, TermAt nodes symbol bindings.val.length v term) →
      ∃ rank, ViewRank nodes symbol bindings v rank := by
    rintro v ⟨term, decoded⟩
    obtain ⟨weight, expansion⟩ := ranked.expand term
    exact ⟨weight, term, term.bind θ, decoded, expansion⟩
  exact ⟨fun v => if h : ∃ term, TermAt nodes symbol bindings.val.length v term
      then (existsRank v h).choose else 0,
    fun v valid => by simpa only [dite_eq_left valid] using (existsRank v valid).choose_spec⟩

theorem ViewRank.unique {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v : View} {i j : Nat}
    (one : ViewRank nodes symbol bindings v i) (two : ViewRank nodes symbol bindings v j) : i = j := by
  obtain ⟨_, _, raw, expanded⟩ := one
  obtain ⟨_, _, raw', expanded'⟩ := two
  obtain rfl := term_unique raw raw'
  exact (expanded.unique expanded').2

theorem ViewRank.hop_lt {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v next : View} {rank : Nat} (before : ViewRank nodes symbol bindings v rank)
    (edge : Link nodes bindings v next) :
    ∃ nextRank < rank, ViewRank nodes symbol bindings next nextRank := by
  obtain ⟨_, _, raw, expanded⟩ := before
  obtain ⟨index, head, found⟩ := edge
  have expected := term_unique raw (.var head)
  subst_vars
  cases expanded with
  | free empty => simp [slot, found] at empty
  | bound stored rhs suffix =>
    have atIndex : slot bindings.val index.val = some next := by simp [slot, found]
    obtain rfl := Option.some.inj (stored.symm.trans atIndex)
    exact ⟨_, Nat.lt_succ_self _, _, _, rhs, suffix⟩

theorem ViewRank.app_sum {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v left right : View} {rank : Nat} (before : ViewRank nodes symbol bindings v rank)
    (head : HeadAt nodes bindings.val.length v (.App left right)) :
    ∃ l r, ViewRank nodes symbol bindings left l ∧ ViewRank nodes symbol bindings right r ∧ rank = l + r + 1 := by
  obtain ⟨_, _, raw, expanded⟩ := before
  cases raw with
  | var root => cases head_unique root head
  | sym root => cases head_unique root head
  | app root hl hr =>
    obtain ⟨rfl, rfl⟩ := view.Head.App.inj (head_unique root head)
    cases expanded with
    | app l r => exact ⟨_, _, ⟨_, _, hl, l⟩, ⟨_, _, hr, r⟩, rfl⟩

theorem ViewRank.positive {nodes : Slice Node} {symbol : Nat → Sym} {bindings : Slice (Option View)}
    {v : View} {rank : Nat} (before : ViewRank nodes symbol bindings v rank) : 0 < rank := by
  obtain ⟨_, _, _, expanded⟩ := before
  cases expanded <;> omega

end RwLogVerified.Runtime.Term
