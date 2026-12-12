import RwLogVerified.SourceCertificate
import RwLogVerified.DirectTerm.Occurs

/-! The actual protected readback inspects the checked raw source tape or
the scoped term arena under the exact unifier substitution. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View Head HeadAt TermAt Model slot)

structure ReadContext where
  symbols : Slice String
  source : Slice SourceCertificate.TermRecord
  base : Slice Node
  spell : Nat → Sym
  scope : readback.Scope
  subst : Nat → Pat

def ReadContext.Well (ctx : ReadContext) : Prop :=
  match ctx.scope with
  | .Source => ∀ id : Usize, ∀ spelling, ctx.symbols.val[id.val]? = some spelling → ctx.spell id.val = spelling
  | .Solved bank => Model ctx.base ctx.spell bank.val.length bank.val ctx.subst

def ReadContext.Input (ctx : ReadContext) (view : View) (p : Pat) : Prop :=
  match ctx.scope with
  | .Source => ∃ raw, SourceCertificate.TermAt ctx.symbols ctx.source view.term raw ∧
      SourceCertificate.rawPattern raw = p
  | .Solved bank => ∃ input, TermAt ctx.base ctx.spell bank.val.length view input ∧ input.bind ctx.subst = p

def Keeps (before after : Slice Node) : Prop :=
  ∀ i : Nat, ∀ node, before.val[i]? = some node → after.val[i]? = some node

theorem head_kept {before after : Slice Node} {width : Nat} {view : View} {head : Head}
    (kept : Keeps before after) (exactHead : HeadAt before width view head) : HeadAt after width view head := by
  cases head with
  | Var index =>
    obtain ⟨id, stored, rest⟩ := exactHead
    exact ⟨id, kept _ _ stored, rest⟩
  | Sym _ => exact kept _ _ exactHead
  | App _ _ => exact ⟨kept _ _ exactHead.1, exactHead.2⟩

theorem term_kept {before after : Slice Node} {spell : Nat → Sym} {wider width : Nat} {view : View} {p : Pat}
    (kept : Keeps before after) (widen : width ≤ wider) (exactTerm : TermAt before spell width view p) :
    TermAt after spell wider view p := by
  induction exactTerm with
  | var root =>
    obtain ⟨id, stored, equal, inside⟩ := root
    exact .var ⟨id, kept _ _ stored, equal, inside.trans_le widen⟩
  | sym root => exact .sym (kept _ _ root)
  | app root _ _ fn arg => exact .app ⟨kept _ _ root.1, root.2⟩ fn arg

private theorem source_unique {symbols : Slice String} {source : Slice SourceCertificate.TermRecord}
    {id : Usize} {left right : SourceCertificate.RawTerm}
    (a : SourceCertificate.TermAt symbols source id left)
    (b : SourceCertificate.TermAt symbols source id right) : left = right := by
  induction a generalizing right with
  | var stored =>
    cases b with
    | var other => simpa [stored] using other
    | sym other _ => simp [stored] at other
    | app other _ _ _ _ => simp [stored] at other
  | sym stored spelling =>
    cases b with
    | var other => simp [stored] at other
    | sym other named =>
      have same := Option.some.inj (stored.symm.trans other)
      simp only [Prod.mk.injEq, true_and, and_true] at same
      subst same
      simp_all
    | app other _ _ _ _ => simp [stored] at other
  | app stored _ _ _ _ fn arg =>
    cases b with
    | var other => simp [stored] at other
    | sym other _ => simp [stored] at other
    | app other _ _ f x =>
      have same := Option.some.inj (stored.symm.trans other)
      simp only [Prod.mk.injEq, true_and] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [fn f, arg x]

theorem ReadContext.input_unique {ctx : ReadContext} {v : View} {p q : Pat}
    (left : ctx.Input v p) (right : ctx.Input v q) : p = q := by
  unfold ReadContext.Input at left right
  split at left <;> rename_i byScope
  · rw [byScope] at right
    obtain ⟨p0, hp, rfl⟩ := left
    obtain ⟨q0, hq, rfl⟩ := right
    rw [source_unique hp hq]
  · rw [byScope] at right
    obtain ⟨p0, hp, rfl⟩ := left
    obtain ⟨q0, hq, rfl⟩ := right
    rw [Runtime.Term.term_unique hp hq]

def InspectAt (ctx : ReadContext) (p : Pat) : Option view.Hop → Prop
  | some (.Link next) => ctx.Input next p
  | some (.Ready (.Var index)) => p = .var index.val
  | some (.Ready (.Sym code)) => p = .sym (ctx.spell code.val)
  | some (.Ready (.App left right)) => ∃ a b, ctx.Input left a ∧ ctx.Input right b ∧ p = .app a b
  | none => False

/-- Actual scope inspection reads the exact variable/constructor of the
logical term, or makes a delayed binding hop that preserves its meaning. -/
theorem inspect_spec (ctx : ReadContext) (nodes : Slice Node) (v : View) (p : Pat)
    (well : ctx.Well) (keeps : Keeps ctx.base nodes) (rep : ctx.Input v p) :
    ctx.scope.inspect ctx.source nodes v ⦃ result => InspectAt ctx p result ⦄ := by
  unfold ReadContext.Input at rep
  unfold ReadContext.Well at well
  unfold readback.Scope.inspect
  split
  · rename_i byScope
    rw [byScope] at rep well
    obtain ⟨raw, sourceAt, rfl⟩ := rep
    unfold readback.source_head
    rw [Runtime.Term.slice_get_list]
    cases sourceAt with
    | var stored =>
      rw [stored]
      simp only [bind_ok]
      rename_i index
      change (do
        let h ← ok (some (view.Head.Var index))
        match h with
        | none => ok none
        | some head => ok (some (view.Hop.Ready head))) ⦃ result => InspectAt ctx _ result ⦄
      simp only [bind_ok, WP.spec_ok, InspectAt, SourceCertificate.rawPattern]
    | sym stored named =>
      rw [stored]
      simp only [bind_ok]
      rename_i index spelling
      change (do
        let h ← ok (some (view.Head.Sym index))
        match h with
        | none => ok none
        | some head => ok (some (view.Hop.Ready head))) ⦃ result => InspectAt ctx (.sym spelling) result ⦄
      simpa only [bind_ok, WP.spec_ok, InspectAt] using congrArg RwLog.Term.sym (well _ _ named).symm
    | app stored leftBefore rightBefore fn arg =>
      rw [stored]
      simp only [bind_ok]
      rename_i left right fnRaw argRaw
      change (do
        let h ← if left < v.term then
          if right < v.term then ok (some (view.Head.App ⟨left, 0#usize⟩ ⟨right, 0#usize⟩)) else ok none
          else ok none
        match h with
        | none => ok none
        | some head => ok (some (view.Hop.Ready head))) ⦃ result => InspectAt ctx _ result ⦄
      simp only [leftBefore, rightBefore, ite_true, bind_ok, WP.spec_ok, InspectAt]
      refine ⟨_, _, ?_, ?_, rfl⟩ <;> unfold ReadContext.Input <;> rw [byScope]
      · exact ⟨_, fn, rfl⟩
      · exact ⟨_, arg, rfl⟩
  · rename_i bank byScope
    rw [byScope] at rep well
    obtain ⟨old, oldAt, rfl⟩ := rep
    have valid : Runtime.Term.ValidView nodes ctx.spell bank.deref.val.length v := by
      rw [Runtime.Term.deref_list]
      exact ⟨old, term_kept keeps le_rfl oldAt⟩
    step with Runtime.Term.hop_spec nodes bank.deref v as ⟨result, justified⟩
    cases result with
    | Err error =>
      cases error with
      | Limit => exact justified.elim
      | Malformed => exact (justified (Runtime.Term.valid_head valid)).elim
    | Ok result =>
      cases result with
      | Link next =>
        simp only [WP.spec_ok, InspectAt]
        obtain ⟨index, head, stored⟩ := justified
        rw [Runtime.Term.deref_list] at head stored
        obtain ⟨p, termAt, equal⟩ := well.solves index.val next (by simp [slot, stored])
        have input : ctx.Input next (old.bind ctx.subst) := by
          unfold ReadContext.Input
          rw [byScope]
          have original : old = .var index.val := Runtime.Term.term_unique (term_kept keeps le_rfl oldAt) (.var head)
          exact ⟨p, termAt, by rw [original, RwLog.Term.bind_var, equal]⟩
        exact input
      | Ready head =>
        obtain ⟨observed, free⟩ := justified
        rw [Runtime.Term.deref_list] at observed
        cases oldAt with
        | var root =>
          have same := Runtime.Term.head_unique observed (head_kept keeps root)
          rw [same] at free
          rw [same]
          have unbound := free
          change bank.deref.val[_]? = some none at unbound
          rw [Runtime.Term.deref_list] at unbound
          simp only [WP.spec_ok, InspectAt, RwLog.Term.bind_var]
          exact well.identity _ (by simp [slot, unbound])
        | sym root =>
          rw [Runtime.Term.head_unique observed (head_kept keeps root)]
          simp only [WP.spec_ok, InspectAt, RwLog.Term.bind_sym]
        | app root fn arg =>
          rw [Runtime.Term.head_unique observed (head_kept keeps root)]
          simp only [WP.spec_ok, InspectAt, RwLog.Term.bind_app]
          refine ⟨_, _, ?_, ?_, rfl⟩ <;> unfold ReadContext.Input <;> rw [byScope]
          · exact ⟨_, fn, rfl⟩
          · exact ⟨_, arg, rfl⟩

end RwLogVerified.DirectReference
