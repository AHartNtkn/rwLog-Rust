import RwLogAnswers.Alpha
import RwLogAnswers.Intern
import RwLogAnswers.Model

/-! Delayed readback transports a checked source view to a checked arena
handle under its final, densely allocated alpha environment. The trace is a
proof relation over local decisions, so the executable retains only its
existing visit stack and memo table. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

def atZero (id : Usize) : View := ⟨id, 0#usize⟩

def alphaName (allocated : List Nat) (sourceSlot : Nat) : Nat :=
  allocated.idxOf sourceSlot

theorem issued_eq {allocated : List Nat} {sourceSlot dense : Nat}
    (unique : allocated.Nodup) (code : allocated[dense]? = some sourceSlot) :
    alphaName allocated sourceSlot = dense := by
  have member := List.mem_of_getElem? code
  obtain ⟨inside, chosen⟩ := List.getElem?_eq_some_iff.mp code
  obtain ⟨firstInside, first⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_idxOf member)
  exact (unique.getElem_inj_iff (hi := firstInside) (hj := inside)).mp (first.trans chosen.symm)

/-- A resolved source hole is substituted before its free variable is
assigned a dense code. Application receipts check the decoded child handles
and keep both output edges in the returned arena node. -/
inductive Reifies (nodes : Slice Node) (bindings : Slice (Option View)) (allocated : List Nat) :
    View → Usize → Prop where
  | link {source next : View} {id : Usize}
      (step : Link nodes bindings source next)
      (body : Reifies nodes bindings allocated next id) :
      Reifies nodes bindings allocated source id
  | var {source : View} {slot dense id : Usize}
      (head : Ready nodes bindings source (.Var slot))
      (code : allocated[dense.val]? = some slot.val)
      (stored : Stored nodes id (.Var dense)) :
      Reifies nodes bindings allocated source id
  | sym {source : View} {code : Usize}
      (head : Ready nodes bindings source (.Sym code)) :
      Reifies nodes bindings allocated source source.term
  | app {source left right : View} {actualLeft actualRight id : Usize}
      (head : Ready nodes bindings source (.App left right))
      (leftAt : Reifies nodes bindings allocated left actualLeft)
      (rightAt : Reifies nodes bindings allocated right actualRight)
      (stored : Stored nodes id (.App actualLeft actualRight)) :
      Reifies nodes bindings allocated source id

/-- Cache entries stay valid while the same job allocates more alpha codes
or the engine appends unrelated arena nodes. -/
theorem Reifies.stable {before after : Slice Node} {bindings : Slice (Option View)}
    {allocated : List Nat} {source : View} {id : Usize}
    (arena : PrefixAt before after) (tail : List Nat)
    (h : Reifies before bindings allocated source id) :
    Reifies after bindings (allocated ++ tail) source id := by
  induction h with
  | link step _ ih => exact .link (Link_stable arena step) ih
  | var head code stored =>
    refine .var (Readiness_stable arena head) ?_ (stored.stable arena)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp code).1]
    exact code
  | sym head => exact .sym (Readiness_stable arena head)
  | app head _ _ stored left right =>
    exact .app (Readiness_stable arena head) left right (stored.stable arena)

private theorem view_var_code {nodes : Slice Node} {bindings : Slice (Option View)}
    {source : View} {symbol : Nat → Sym} {slot : Usize} {term : Pat}
    (h : TermAt nodes symbol bindings.val.length source term)
    (head : HeadAt nodes bindings.val.length source (.Var slot)) : term = .var slot.val :=
  term_unique h (.var head)

/-- A successful readback emits the zonked term, renamed by the one
first-occurrence dictionary used for the entire answer. -/
theorem Reifies.exact {nodes : Slice Node} {bindings : Slice (Option View)} {allocated : List Nat}
    {source : View} {id : Usize} (h : Reifies nodes bindings allocated source id)
    (unique : allocated.Nodup) (symbol : Nat → Sym) (θ : Nat → Pat)
    (solution : Model nodes symbol bindings.val.length bindings.val θ)
    {term : Pat} (shape : TermAt nodes symbol bindings.val.length source term) :
    TermAt nodes symbol allocated.length (atZero id) ((term.bind θ).rename (alphaName allocated)) := by
  induction h generalizing term with
  | @link source next id edge body ih =>
    obtain ⟨slot, head, bound⟩ := edge
    rw [view_var_code shape head, Term.bind_var]
    have entry : RwLogVerified.Runtime.Term.slot bindings.val slot.val = some next := by
      simp [RwLogVerified.Runtime.Term.slot, bound]
    obtain ⟨target, represented, reflects⟩ := solution.solves slot.val next entry
    rw [reflects]
    exact ih represented
  | @var source slot dense id head code stored =>
    have sourceShape := view_var_code shape head.1
    have free : RwLogVerified.Runtime.Term.slot bindings.val slot.val = none := by
      simp [RwLogVerified.Runtime.Term.slot, show bindings.val[slot.val]? = some none from head.2]
    have assigned : alphaName allocated slot.val = dense.val := issued_eq unique code
    rw [sourceShape, Term.bind_var, solution.identity _ free]
    change TermAt nodes symbol allocated.length (atZero id) (.var (alphaName allocated slot.val))
    rw [assigned]
    have zero : (atZero id).offset.val = 0 := rfl
    exact .var ⟨dense, stored.1, by rw [zero, Nat.zero_add], (List.getElem?_eq_some_iff.mp code).1⟩
  | sym head =>
    have exactShape := term_unique shape (.sym head.1)
    rw [exactShape]
    exact .sym head.1
  | @app source leftView rightView actualLeft actualRight id head leftAt rightAt stored left right =>
    cases shape with
    | var hVar => cases head_unique hVar head.1
    | sym hSym => cases head_unique hSym head.1
    | app hApp first second =>
      obtain ⟨rfl, rfl⟩ := view.Head.App.inj (head_unique hApp head.1)
      have outputRoot : HeadAt nodes allocated.length (atZero id) (.App (atZero actualLeft) (atZero actualRight)) :=
        ⟨stored.1, rfl, rfl, stored.2.1, stored.2.2⟩
      exact .app outputRoot (left first) (right second)

end RwLogAnswers
