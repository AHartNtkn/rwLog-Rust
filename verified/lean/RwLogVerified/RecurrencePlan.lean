import RwLog.Optimized.Recurrence
import RwLogVerified.FinitePlanHelpers
import RwLogVerified.RootBoundary

/-!
# Verified native constant-increment summaries

The recognizer preserves the source snapshot, while capped term scans
recover the unary stride and ground boundaries. Membership uses the
source summary's exact arithmetic decision.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.RecurrencePlan

open RwLog.Optimized.Recurrence
open RwLog.Optimized.Closure (groundPattern)
open RwLogVerified.WordPlan (Reads)
open RwLogVerified.RootBoundary (inspect_spec)
open RwLogVerified.FinitePlan (GroundAt groundPattern_injective)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- Decode the two designated constructor codes in the current encoding. -/
def signature (nm : Option Nat → Sym) (symbols : recurrence_plan.Symbols) : Signature :=
  ⟨nm (some symbols.zero.val), nm (some symbols.successor.val)⟩

def model (summary : recurrence_plan.Summary) : Summary := ⟨summary.stride.val⟩

/-- The native compact answer represents exactly the checked source summary. -/
def SummaryAt (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (summary : recurrence_plan.Summary) : Prop :=
  recognize (signature nm summary.symbols) P q = some (model summary)

theorem SummaryAt.semAt {P : Program} {q : Rel} {summary : recurrence_plan.Summary}
    (h : SummaryAt nm P q summary) (M : Interp) :
    P.semAt M q = (model summary).pairs (signature nm summary.symbols) :=
  recognize_semAt h M

/-- A tower scan uses at most two inspections for every allowed layer
and two further inspections at the limiting boundary. -/
def scanBudget (limit : Nat) : Nat := 2 * limit + 2

def compileBudget (limit : Usize) : Nat := 3 + (2 + scanBudget limit.val + 1)

def groundBudget (limit : Usize) : Nat := 1 + (scanBudget limit.val + 1)

private theorem is_symbol_spec (arena : store.Store) (term : store.TermId) (symbol : U32)
    (hi : Inv arena) (hr : Room arena 1) :
    recurrence_plan.is_symbol arena term symbol ⦃ ok next =>
      Reads arena next 1 ∧ (ok = true ↔ arena.nodes.val[term.val]? = some (.Sym symbol)) ⦄ := by
  unfold recurrence_plan.is_symbol
  step with inspect_spec arena term hi hr as ⟨node, next, hn, hread⟩
  rw [← hn]
  cases node with
  | none => exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
  | some node =>
    cases node
    all_goals try exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
    case Sym code => by_cases he : code = symbol <;> simp [he, hread]

private theorem empty_constraints_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena 1) :
    recurrence_plan.empty_constraints arena term ⦃ ok next =>
      Reads arena next 1 ∧ (ok = true ↔ arena.nodes.val[term.val]? = some .Nil) ⦄ := by
  unfold recurrence_plan.empty_constraints
  step with inspect_spec arena term hi hr as ⟨node, next, hn, hread⟩
  rw [← hn]
  cases node with
  | none => exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
  | some node => cases node <;> exact (WP.spec_ok _).mpr ⟨hread, by simp⟩

private theorem is_variable_spec (arena : store.Store) (term : store.TermId)
    (hi : Inv arena) (hr : Room arena 1) :
    recurrence_plan.is_variable arena term ⦃ ok next =>
      Reads arena next 1 ∧ (ok = true → ∃ n, arena.nodes.val[term.val]? = some n ∧ IsVarNode n) ⦄ := by
  unfold recurrence_plan.is_variable
  step with inspect_spec arena term hi hr as ⟨node, next, hn, hread⟩
  rw [← hn]
  cases node with
  | none => exact (WP.spec_ok _).mpr ⟨hread, by simp⟩
  | some node => cases node <;> exact (WP.spec_ok _).mpr ⟨hread, by simp [IsVarNode]⟩

private theorem repr_symbol_iff (hnm : Function.Injective nm) {nodes : List store.Node}
    {index : Nat} {p : Pat} {code : U32} (h : Repr nm nodes index p) :
    nodes[index]? = some (.Sym code) ↔ p = .sym (nm (some code.val)) := by
  refine ⟨h.of_sym, ?_⟩
  intro hs
  cases h with
  | var | app => cases hs
  | nil _ => cases hnm (Term.sym.inj hs)
  | sym he =>
    rename_i f
    have heq := Option.some.inj (hnm (Term.sym.inj hs))
    have heq' : f = code := by scalar_tac
    simpa only [heq'] using he

private def Leaf (p : Pat) : Prop :=
  match p with
  | .app _ _ => False
  | _ => True

private def LeafNode (p : store.Node) : Prop :=
  match p with
  | .App _ _ => False
  | _ => True

private theorem repr_leaf {nodes : List store.Node} {index : Nat} {p : Pat} {node : store.Node}
    (h : Repr nm nodes index p) (hn : nodes[index]? = some node) (hl : LeafNode node) : Leaf p := by
  cases h with
  | var | sym | nil => trivial
  | app ha _ _ =>
    rw [ha] at hn
    obtain rfl := Option.some.inj hn
    exact hl

private theorem tower_unique (successor : Sym) {a b : Pat} (ha : Leaf a) (hb : Leaf b)
    {i j : Nat} (h : tower successor i a = tower successor j b) :
    i = j ∧ a = b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, h⟩
    | succ j => rw [show a = .app (.sym successor) (tower successor j b) from h] at ha; exact ha.elim
  | succ i ih =>
    cases j with
    | zero => rw [show b = .app (.sym successor) (tower successor i a) from h.symm] at hb; exact hb.elim
    | succ j =>
      obtain ⟨hk, he⟩ := ih (Term.app.inj h).2
      exact ⟨congrArg Nat.succ hk, he⟩

private theorem tower_snoc (successor : Sym) (n : Nat) (tail : Pat) :
    tower successor n (.app (.sym successor) tail) = tower successor (n + 1) tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tower, ih]

private def IsTower (successor : Sym) (p : Pat) : Prop :=
  ∃ k tail, Leaf tail ∧ p = tower successor k tail

private theorem isTower_tail (successor : Sym) (i : Nat) (p : Pat)
    (h : IsTower successor (tower successor i p)) : IsTower successor p := by
  induction i with
  | zero => exact h
  | succ i ih =>
    apply ih
    obtain ⟨k, terminal, hterminal, ht⟩ := h
    cases k with
    | zero =>
      rw [show terminal = .app (.sym successor) (tower successor i p) from ht.symm] at hterminal
      exact hterminal.elim
    | succ k => exact ⟨k, terminal, hterminal, (Term.app.inj ht).2⟩

private theorem not_tower_app (successor : Sym) (head tail : Pat)
    (hhead : head ≠ .sym successor) : ¬ IsTower successor (.app head tail) := by
  rintro ⟨n, base, hb, he⟩
  cases n with
  | zero =>
    change Term.app head tail = base at he
    rw [← he] at hb
    exact hb
  | succ n => exact hhead (Term.app.inj he).1

private def TowerAt (nm : Option Nat → Sym) (arena : store.Store) (successor : U32)
    (limit : Usize) (p : Pat) : recurrence_plan.Tower → Prop
  | .End depth term => depth.val ≤ limit.val ∧ ∃ tail, Leaf tail ∧
      Repr nm arena.nodes.val term.val tail ∧ p = tower (nm (some successor.val)) depth.val tail
  | .Unsupported => ¬ IsTower (nm (some successor.val)) p
  | .CapacityLimit => True

private theorem scan_tower_spec (hnm : Function.Injective nm) (arena : store.Store)
    (term : store.TermId) (successor : U32) (limit : Usize) (p : Pat)
    (hi : Inv arena) (hp : Repr nm arena.nodes.val term.val p)
    (hr : Room arena (scanBudget limit.val)) :
    recurrence_plan.scan_tower arena term successor limit ⦃ result next =>
      Reads arena next (scanBudget limit.val) ∧ TowerAt nm arena successor limit p result ⦄ := by
  let headName := nm (some successor.val)
  unfold recurrence_plan.scan_tower recurrence_plan.scan_tower_loop
  apply loop.spec_decr_nat
    (fun state : store.TermId × store.Store × Usize => limit.val - state.2.2.val)
    (fun state => state.2.2.val ≤ limit.val ∧ Reads arena state.2.1 (2 * state.2.2.val) ∧
      ∃ tail, Repr nm arena.nodes.val state.1.val tail ∧ p = tower headName state.2.2.val tail)
  · rintro ⟨term, current, depth⟩ ⟨hle, hprev, tail, hrepr, htower⟩
    unfold recurrence_plan.scan_tower_loop.body
    dsimp only at hle hprev hrepr htower ⊢
    have hr2 : Room current 2 := hprev.room (hr.mono (by unfold scanBudget; omega))
    step with inspect_spec current term hprev.inv (hr2.mono (by decide))
      as ⟨found, after, hn, hread⟩
    have hread' := hprev.trans hread
    rw [hprev.nodes] at hn
    have hend (node : store.Node) (hn : arena.nodes.val[term.val]? = some node) (hLeaf : LeafNode node) :
        Reads arena after (scanBudget limit.val) ∧
          TowerAt nm arena successor limit p (.End depth term) :=
      ⟨hread'.mono (by unfold scanBudget; omega), hle, tail, repr_leaf hrepr hn hLeaf, hrepr, htower⟩
    cases found with
    | none =>
      have h := List.getElem?_eq_getElem hrepr.lt
      rw [← hn] at h
      contradiction
    | some node =>
      cases node
      all_goals try exact (WP.spec_ok _).mpr (hend _ hn.symm trivial)
      case App head argument =>
        obtain ⟨f, arg, rfl, hf, ha⟩ := hrepr.of_app hn.symm
        have hroomNext : Room after 1 := hread.room hr2
        step with is_symbol_spec after head successor hread.inv hroomNext
          as ⟨isSymbol, next, hsymbol, hhead⟩
        rw [hread'.nodes, repr_symbol_iff hnm hf] at hhead
        have htotal := hprev.trans (hread.trans hsymbol)
        split
        · rename_i hs
          have he := hhead.mp hs
          subst f
          split
          · exact (WP.spec_ok _).mpr
              ⟨htotal.mono (by unfold scanBudget; omega), trivial⟩
          · rename_i hne
            have hlt : depth.val < limit.val := by scalar_tac
            step with Usize.add_spec (x := depth) (y := 1#usize) (by scalar_tac)
              as ⟨depth', hdepth'⟩
            have hd : depth'.val = depth.val + 1 := by scalar_tac
            refine ⟨by omega, htotal.mono (by omega), ⟨arg, ha, ?_⟩, by omega⟩
            rw [hd, ← tower_snoc]
            exact htower
        · rename_i hnot
          rw [WP.spec_ok]
          refine ⟨htotal.mono (by unfold scanBudget; omega), ?_⟩
          intro h
          apply not_tower_app headName f arg (fun he => hnot (hhead.mpr he))
          apply isTower_tail headName depth.val
          exact htower ▸ h
  · exact ⟨by simp, Reads.refl arena hi 0, p, hp, rfl⟩


private theorem reads_seed_spec (arena : store.Store) (value : span.Span) (zero : U32)
    (source : Span) (hi : Inv arena) (hs : SpanAt nm arena.nodes.val value source) (hr : Room arena 3) :
    recurrence_plan.reads_seed arena value zero ⦃ result next =>
      Reads arena next 3 ∧
        (result = true → source = ⟨.sym (nm (some zero.val)), .sym (nm (some zero.val)), []⟩) ⦄ := by
  unfold recurrence_plan.reads_seed
  step with is_symbol_spec arena value.l zero hi (hr.mono (by decide)) as ⟨left, a1, h1, hl⟩
  split
  · rename_i hokL
    have hroomL : Room a1 2 := h1.room hr
    step with is_symbol_spec a1 value.r zero h1.inv (hroomL.mono (by decide)) as ⟨right, a2, h2, hR⟩
    have h12 := h1.trans h2
    split
    · rename_i hokR
      have hroomR : Room a2 1 := h12.room hr
      refine WP.spec_mono (empty_constraints_spec a2 value.c h2.inv hroomR) ?_
      rintro ⟨accepted, out⟩ ⟨h3, hc⟩
      refine ⟨h12.trans h3, fun hokC => ?_⟩
      have hl' := hs.l.of_sym (hl.mp hokL)
      have hr' := hs.r.of_sym ((h1.lookup _ _).mp (hR.mp hokR))
      have hc' : source.c = [] := encList_inj _ (hs.c.of_nil ((h12.lookup _ _).mp (hc.mp hokC)))
      cases source
      simp only [Span.mk.injEq]
      exact ⟨hl', hr', hc'⟩
    · exact (WP.spec_ok _).mpr ⟨h12.mono (by decide), by simp⟩
  · exact (WP.spec_ok _).mpr ⟨h1.mono (by decide), by simp⟩

private def IncrementAt (nm : Option Nat → Sym) (symbols : recurrence_plan.Symbols)
    (limit : Usize) (source : Span) : recurrence_plan.Compilation → Prop
  | .Complete summary =>
    summary.symbols = symbols ∧ summary.stride.val ≤ limit.val ∧
      ∃ x, RelOf.span source = increment (signature nm symbols) x summary.stride.val
  | .Unsupported | .CapacityLimit => True

private theorem read_increment_spec (hnm : Function.Injective nm) (arena : store.Store)
    (value : span.Span) (source : Span) (symbols : recurrence_plan.Symbols) (limit : Usize)
    (hi : Inv arena) (hs : SpanAt nm arena.nodes.val value source) (hr : Room arena (2 + scanBudget limit.val + 1)) :
    recurrence_plan.read_increment arena value symbols limit ⦃ result next =>
      Reads arena next (2 + scanBudget limit.val + 1) ∧ IncrementAt nm symbols limit source result ⦄ := by
  unfold recurrence_plan.read_increment
  step with is_variable_spec arena value.l hi (hr.mono (by omega)) as ⟨isVar, a1, h1, hv⟩
  split
  · rename_i hokVar
    have hroomVar : Room a1 1 := h1.room (hr.mono (by omega))
    step with empty_constraints_spec a1 value.c h1.inv hroomVar as ⟨isEmpty, a2, h2, hc⟩
    have h12 := h1.trans h2
    split
    · rename_i hokEmpty
      have hroomScan : Room a2 (scanBudget limit.val) := h12.room (hr.mono (by omega))
      step with scan_tower_spec hnm a2 value.r symbols.successor limit source.r h2.inv
        (h12.extends.repr hs.r) hroomScan as ⟨scan, a3, h3, hscan⟩
      have h123 := h12.trans h3
      cases scan with
      | Unsupported | CapacityLimit =>
        exact (WP.spec_ok _).mpr ⟨h123.mono (by omega), trivial⟩
      | End stride tail =>
        have hroomTail : Room a3 1 := h123.room hr
        step with same_spec a3 value.l tail h3.inv hroomTail as ⟨isSame, out, hsame, hkeep⟩
        have h4 : Reads a3 out 1 := ⟨hkeep.inv, hkeep.nodes, hkeep.tbl, hkeep.ticks.le⟩
        have h1234 := h123.trans h4
        split
        · rename_i hokSame
          rw [WP.spec_ok]
          obtain ⟨hle, pat, _, hpat, ht⟩ := hscan
          obtain ⟨v, he, hvn⟩ := hv hokVar
          obtain ⟨x, hx, _⟩ := hs.l.of_var he hvn
          have heq : value.l.val = tail.val := by simpa [hsame] using hokSame
          rw [h12.nodes, ← heq] at hpat
          have hp : source.l = pat := hs.l.unique hpat
          have hc' : source.c = [] := encList_inj _ (hs.c.of_nil ((h1.lookup _ _).mp (hc.mp hokEmpty)))
          refine ⟨h1234, rfl, hle, x, ?_⟩
          change RelOf.span source = RelOf.span ⟨.var x, tower _ _ (.var x), []⟩
          cases source
          simp only [RelOf.span.injEq, Span.mk.injEq] at *
          exact ⟨hx, by rw [ht, ← hp, hx, signature], hc'⟩
        · exact (WP.spec_ok _).mpr ⟨h1234, trivial⟩
    · exact (WP.spec_ok _).mpr ⟨h12.mono (by omega), trivial⟩
  · exact (WP.spec_ok _).mpr ⟨h1.mono (by omega), trivial⟩

def CompilationAt (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (symbols : recurrence_plan.Symbols) (limit : Usize) : recurrence_plan.Compilation → Prop
  | .Complete summary =>
    summary.symbols = symbols ∧ summary.stride.val ≤ limit.val ∧ SummaryAt nm P q summary
  | .Unsupported | .CapacityLimit => True

/-- A successful source compilation proves the exact summary and preserves
the arena. A capacity refusal and an unsupported shape remain distinguishable. -/
theorem try_summary_spec (hnm : Function.Injective nm) (arena : store.Store) (defs : Slice eval.Expr)
    (expr : eval.Expr) (symbols : recurrence_plan.Symbols) (limit : Usize) (P : Program) (q : Rel)
    (hi : Inv arena) (hp : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q)
    (hr : Room arena (compileBudget limit)) :
    recurrence_plan.try_summary arena defs expr symbols limit ⦃ result next =>
      Reads arena next (compileBudget limit) ∧ CompilationAt nm P q symbols limit result ⦄ := by
  have unsupported (q : Rel) : Reads arena arena (compileBudget limit) ∧
      CompilationAt nm P q symbols limit .Unsupported := ⟨Reads.refl _ hi _, trivial⟩
  unfold recurrence_plan.try_summary
  cases hq <;> try exact (WP.spec_ok _).mpr (unsupported _)
  case call index =>
    dsimp only
    split
    · exact (WP.spec_ok _).mpr (unsupported _)
    · rename_i hbound
      have hindex : index.val < defs.val.length := by scalar_tac
      step with Slice.index_usize_spec defs index hindex as ⟨body, hbody⟩
      have hexpr := hp index.val
      rw [List.getElem?_eq_getElem hindex, ← hbody] at hexpr
      generalize hb : P.body (names index.val) = sourceBody at hexpr
      cases hexpr <;> try exact (WP.spec_ok _).mpr (unsupported _)
      case or hseed hrecurrence =>
        cases hseed <;> try exact (WP.spec_ok _).mpr (unsupported _)
        case span hseed =>
          cases hrecurrence <;> try exact (WP.spec_ok _).mpr (unsupported _)
          case seq hcall hedge =>
            cases hcall <;> try exact (WP.spec_ok _).mpr (unsupported _)
            case call recur =>
              cases hedge <;> try exact (WP.spec_ok _).mpr (unsupported _)
              case span hedge =>
                dsimp only
                split
                · exact (WP.spec_ok _).mpr (unsupported _)
                · rename_i hname
                  have hindexEq : index = recur := by scalar_tac
                  subst recur
                  step with reads_seed_spec arena _ symbols.zero _ hi hseed
                    (hr.mono (by simp [compileBudget])) as ⟨accepted, a1, hread, hsource⟩
                  split
                  · rename_i haccepted
                    have hroom : Room a1 (2 + scanBudget limit.val + 1) := hread.room hr
                    refine WP.spec_mono (read_increment_spec hnm a1 _ _ symbols limit hread.inv
                      (hedge.extends hread.extends) hroom) ?_
                    rintro ⟨result, next⟩ ⟨hnext, hinc⟩
                    refine ⟨hread.trans hnext, ?_⟩
                    cases result
                    case Complete summary =>
                      obtain ⟨hsym, hlimit, x, hx⟩ := hinc
                      refine ⟨hsym, hlimit, recognize_iff.mpr ⟨_, x, rfl, ?_⟩⟩
                      rw [hb, hx, hsource haccepted, hsym]
                      rfl
                    all_goals trivial
                  · exact (WP.spec_ok _).mpr ⟨hread.mono (by simp [compileBudget]), trivial⟩


/-- The extracted machine remainder makes the same decision as the
arbitrary-precision source summary on represented inputs. -/
theorem contains_spec (summary : recurrence_plan.Summary) (left right : Usize) :
    recurrence_plan.Summary.contains summary left right ⦃ accepted =>
      accepted = (model summary).accepts left.val right.val ⦄ := by
  unfold recurrence_plan.Summary.contains
  split
  · rename_i hl
    have hleft : left.val = 0 := by scalar_tac
    split
    · rename_i hz
      have hzero : summary.stride.val = 0 := by scalar_tac
      have hright : right = 0#usize ↔ right.val = 0 := by scalar_tac
      simp [WP.spec_ok, model, Summary.accepts, hleft, hzero, hright]
    · rename_i hz
      have hzero : summary.stride.val ≠ 0 := by scalar_tac
      step with Usize.rem_spec right hzero as ⟨r, hrem⟩
      have hr : r = 0#usize ↔ right.val % summary.stride.val = 0 := by scalar_tac
      have rhs : (model summary).accepts left.val right.val =
          decide (right.val % summary.stride.val = 0) := by
        apply Bool.eq_iff_iff.mpr
        simp [model, Summary.accepts, hleft, hzero]
        exact decide_eq_true_iff
      rw [rhs]
      exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hr)
  · rename_i hl
    have hleft : left.val ≠ 0 := by scalar_tac
    simp [WP.spec_ok, model, Summary.accepts, hleft]

private theorem groundPattern_encode (sig : Signature) (n : Nat) :
    groundPattern (encode sig n) = tower sig.successor n (.sym sig.zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Term.app (.sym sig.successor) (groundPattern (encode sig n)) =
      Term.app (.sym sig.successor) (tower sig.successor n (.sym sig.zero))
    rw [ih]

private theorem numeral_of_tower_iff (sig : Signature) (term : GTerm)
    (tail : Pat) (depth : Nat) (hleaf : Leaf tail)
    (ht : groundPattern term = tower sig.successor depth tail) (n : Nat) :
    term = encode sig n ↔ n = depth ∧ tail = .sym sig.zero := by
  constructor
  · intro hs
    rw [hs, groundPattern_encode] at ht
    obtain ⟨hn, htail⟩ := tower_unique sig.successor (a := .sym sig.zero) trivial hleaf ht
    exact ⟨hn, htail.symm⟩
  · rintro ⟨rfl, rfl⟩
    apply groundPattern_injective
    rwa [groundPattern_encode]

private def MembershipAt (nm : Option Nat → Sym) (summary : recurrence_plan.Summary) (p : GTerm × GTerm) :
    recurrence_plan.Membership → Prop
  | .Decided b => b = true ↔ p ∈ (model summary).pairs (signature nm summary.symbols)
  | .CapacityLimit => True

/-- A completed bounded ground conversion decides exact membership. The
read-only work is charged to the arena even for capacity refusals. -/
theorem contains_ground_spec (hnm : Function.Injective nm) (summary : recurrence_plan.Summary)
    (arena : store.Store) (left right : store.TermId) (limit : Usize) (a b : GTerm)
    (hi : Inv arena) (ha : GroundAt nm arena.nodes.val left.val a)
    (hb : GroundAt nm arena.nodes.val right.val b) (hr : Room arena (groundBudget limit)) :
    recurrence_plan.Summary.contains_ground summary arena left right limit ⦃ result next =>
      Reads arena next (groundBudget limit) ∧ MembershipAt nm summary (a, b) result ⦄ := by
  let sig := signature nm summary.symbols
  let arithmetic := model summary
  unfold recurrence_plan.Summary.contains_ground
  step with is_symbol_spec arena left summary.symbols.zero hi
    (hr.mono (by simp [groundBudget])) as ⟨okLeft, a1, h1, hleft⟩
  have hnumLeft : okLeft = true ↔ a = encode sig 0 := by
    rw [hleft, repr_symbol_iff hnm ha.repr]
    have hz : groundPattern (encode sig 0) = .sym (nm (some summary.symbols.zero.val)) := rfl
    exact ⟨fun h => groundPattern_injective (h.trans hz.symm),
      fun h => (congrArg groundPattern h).trans hz⟩
  have hmem : (a, b) ∈ arithmetic.pairs sig ↔
      a = encode sig 0 ∧ ∃ n, arithmetic.stride ∣ n ∧ b = encode sig n :=
    arithmetic.mem_iff sig _
  split
  · rename_i okL
    have hl := hnumLeft.mp okL
    have hroomA : Room a1 (scanBudget limit.val + 1) := h1.room hr
    step with scan_tower_spec hnm a1 right summary.symbols.successor limit (groundPattern b) h1.inv
      (h1.extends.repr hb.repr) (hroomA.mono (Nat.le_add_right _ _)) as ⟨scan, a2, h2, hscan⟩
    have h12 := h1.trans h2
    cases scan with
    | End depth tail =>
      obtain ⟨_, reprTail, htLeaf, htRepr, htower⟩ := hscan
      have hroomB : Room a2 1 := h2.room hroomA
      step with is_symbol_spec a2 tail summary.symbols.zero h2.inv hroomB
        as ⟨matchesBase, out, h3, hbase⟩
      have h123 := h12.trans h3
      rw [h2.nodes, repr_symbol_iff hnm htRepr] at hbase
      have hnum := numeral_of_tower_iff sig b reprTail depth.val htLeaf htower
      split
      · rename_i hok
        have hEq := hbase.mp hok
        step with contains_spec summary 0#usize depth as ⟨accepted, haccepted⟩
        refine ⟨h123.mono (by simp [groundBudget, Nat.add_assoc]), ?_⟩
        change accepted = true ↔ (a, b) ∈ arithmetic.pairs sig
        rw [haccepted]
        have hd : b = encode sig depth.val := (hnum _).mpr ⟨rfl, hEq⟩
        rw [hl, hd]
        exact arithmetic.accepts_iff sig 0 depth.val
      · rename_i hbad
        rw [WP.spec_ok]
        refine ⟨h123.mono (by simp [groundBudget, Nat.add_assoc]), ?_⟩
        change false = true ↔ (a, b) ∈ arithmetic.pairs sig
        rw [hmem]
        exact ⟨by simp, fun ⟨_, n, _, hn⟩ => (hbad (hbase.mpr ((hnum n).mp hn).2)).elim⟩
    | Unsupported =>
      rw [WP.spec_ok]
      refine ⟨h12.mono (by simp [groundBudget]), ?_⟩
      change false = true ↔ (a, b) ∈ arithmetic.pairs sig
      rw [hmem]
      refine ⟨by simp, ?_⟩
      rintro ⟨_, n, _, hn⟩
      have ht : IsTower sig.successor (groundPattern b) :=
        ⟨n, .sym sig.zero, trivial, by rw [hn, groundPattern_encode]⟩
      exact (hscan ht).elim
    | CapacityLimit =>
      exact (WP.spec_ok _).mpr ⟨h12.mono (by simp [groundBudget]), trivial⟩
  · rename_i hbad
    rw [WP.spec_ok]
    refine ⟨h1.mono (by simp [groundBudget]), ?_⟩
    change false = true ↔ (a, b) ∈ arithmetic.pairs sig
    rw [hmem]
    exact ⟨by simp, fun ⟨hs, _⟩ => (hbad (hnumLeft.mpr hs)).elim⟩

/-- Successful native membership decisions refine the checked source
boundary API. A resource refusal leaves the snapshot available. -/
theorem contains_ground_source_spec (hnm : Function.Injective nm) (summary : recurrence_plan.Summary)
    (arena : store.Store) (left right : store.TermId) (limit : Usize) (a b : GTerm)
    (P : Program) (q : Rel) (M : Interp) (hi : Inv arena) (hs : SummaryAt nm P q summary)
    (ha : GroundAt nm arena.nodes.val left.val a) (hb : GroundAt nm arena.nodes.val right.val b)
    (hr : Room arena (groundBudget limit)) :
    recurrence_plan.Summary.contains_ground summary arena left right limit ⦃ result next =>
      Reads arena next (groundBudget limit) ∧
      match result with
      | .Decided decided =>
        tryMembership (signature nm summary.symbols) P q (a, b) = some decided ∧
          (decided = true ↔ (a, b) ∈ P.semAt M q)
      | .CapacityLimit => True ⦄ := by
  refine WP.spec_mono (contains_ground_spec hnm summary arena left right limit a b hi ha hb hr) ?_
  rintro ⟨result, next⟩ ⟨hr, hm⟩
  refine ⟨hr, ?_⟩
  cases result with
  | CapacityLimit => trivial
  | Decided b' =>
    have he : b' = (model summary).acceptsGround (signature nm summary.symbols) (a, b) :=
      Bool.eq_iff_iff.mpr (hm.trans ((model summary).acceptsGround_iff _ _).symm)
    have htry : tryMembership (signature nm summary.symbols) P q (a, b) = some b' := by
      unfold tryMembership
      rw [hs, he]
      rfl
    exact ⟨htry, tryMembership_exact htry M⟩


private theorem ground_extends {a b : store.Store} {i : Nat} {g : GTerm}
    (he : Extends a b) (hg : GroundAt nm a.nodes.val i g) : GroundAt nm b.nodes.val i g := by
  obtain ⟨more, h⟩ := he
  rw [h]
  exact hg.append more

private theorem materialize_loop_spec (initial : store.Store) (sig : Signature) (right : Usize)
    (successor zero : store.TermId) (hi : Inv initial) (hr : Room initial right.val)
    (hs : GroundAt nm initial.nodes.val successor.val (.sym sig.successor))
    (hz : GroundAt nm initial.nodes.val zero.val (encode sig 0)) :
    recurrence_plan.Summary.materialize_loop initial right successor 0#usize zero ⦃ result =>
      Inv result.1 ∧ Extends initial result.1 ∧
        result.1.ticks.val = initial.ticks.val + right.val ∧
        GroundAt nm result.1.nodes.val result.2.val (encode sig right.val) ⦄ := by
  unfold recurrence_plan.Summary.materialize_loop
  apply loop.spec_decr_nat (fun state : store.Store × Usize × store.TermId => right.val - state.2.1.val)
    (fun state => Inv state.1 ∧ Extends initial state.1 ∧ state.2.1.val ≤ right.val ∧
      state.1.ticks.val = initial.ticks.val + state.2.1.val ∧
      GroundAt nm state.1.nodes.val state.2.2.val (encode sig state.2.1.val))
  · rintro ⟨arena, depth, term⟩ ⟨hi, he, hbound, hticks, ht⟩
    unfold recurrence_plan.Summary.materialize_loop.body
    dsimp only at hi he hbound hticks ht ⊢
    split
    · rename_i hlt
      have hb : depth.val < right.val := by scalar_tac
      have hroomNext : Room arena 1 := by unfold Room at hr ⊢; omega
      have hg := ground_extends he hs
      have harg : ArgOK arena.nodes.val (.App successor term) := ⟨hg.repr.lt, ht.repr.lt⟩
      step with alloc_spec arena (.App successor term) hi harg hroomNext
        as ⟨term', out, hi', ht', _, more, hn, hterm⟩
      step with Usize.add_spec (x := depth) (y := 1#usize) (by scalar_tac) as ⟨depth', hd'⟩
      have hd : depth'.val = depth.val + 1 := by scalar_tac
      have hout : Extends arena out := ⟨more, hn⟩
      refine ⟨hi', he.trans hout, by omega, by omega, ?_, by omega⟩
      rw [hd]
      change GroundAt nm out.nodes.val term'.val (.app (.sym sig.successor) (encode sig depth.val))
      exact .app hterm (ground_extends hout hg) (ground_extends hout ht)
    · rename_i hge
      have hd : depth.val = right.val := by scalar_tac
      rw [WP.spec_ok]
      exact ⟨hi, he, by simpa only [hd] using hticks, hd ▸ ht⟩
  · exact ⟨hi, Extends.refl _, by simp, by simp, hz⟩

/-- Rendering a chosen member reserves constructor capacity before
allocation. Completed conversion spends exactly two symbol allocation
ticks and one application allocation tick per unary constructor. -/
theorem materialize_spec (summary : recurrence_plan.Summary) (arena : store.Store)
    (right limit : Usize) (hi : Inv arena) (hr : Room arena (limit.val + 2)) :
    recurrence_plan.Summary.materialize summary arena right limit ⦃ result next =>
      let sig := signature nm summary.symbols
      let member := (encode sig 0, encode sig right.val) ∈ (model summary).pairs sig
      match result with
      | .Pair first last =>
        Inv next ∧ Extends arena next ∧ right.val ≤ limit.val ∧ member ∧
        next.ticks.val = arena.ticks.val + right.val + 2 ∧
        GroundAt nm next.nodes.val first.val (encode sig 0) ∧
        GroundAt nm next.nodes.val last.val (encode sig right.val)
      | .Outside => next = arena ∧ ¬ member
      | .CapacityLimit => next = arena ∧ limit.val < right.val ∧ member ⦄ := by
  let sig := signature nm summary.symbols
  unfold recurrence_plan.Summary.materialize
  step with contains_spec summary 0#usize right as ⟨accepted, ha⟩
  have hmember : accepted = true ↔
      (encode sig 0, encode sig right.val) ∈ (model summary).pairs sig := by
    rw [ha]
    exact (model summary).accepts_iff sig 0 right.val
  split
  · rename_i haccepted
    have hm := hmember.mp haccepted
    split
    · rename_i hlimit
      exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, hm⟩
    · rename_i hlimit
      have hle : right.val ≤ limit.val := by scalar_tac
      step with alloc_spec arena (.Sym summary.symbols.zero) hi trivial (hr.mono (by omega))
        as ⟨zero, a1, hi1, ht1, _, more1, hn1, hz⟩
      have hzero : GroundAt nm a1.nodes.val zero.val (encode sig 0) := .sym hz
      have hroomFirst : Room a1 1 := by unfold Room at hr ⊢; omega
      step with alloc_spec a1 (.Sym summary.symbols.successor) hi1 trivial hroomFirst
        as ⟨successor, a2, hi2, ht2, _, more2, hn2, hs⟩
      have hroomLoop : Room a2 right.val := by unfold Room at hr ⊢; omega
      have he2 : Extends a1 a2 := ⟨more2, hn2⟩
      step with materialize_loop_spec a2 sig right successor zero hi2 hroomLoop
        (.sym hs) (ground_extends he2 hzero) as ⟨out, term, hi', he', ht', hl⟩
      exact ⟨hi', (show Extends arena a1 from ⟨more1, hn1⟩).trans (he2.trans he'), hle, hm,
        by omega, ground_extends (he2.trans he') hzero, hl⟩
  · rename_i hnot
    exact (WP.spec_ok _).mpr ⟨rfl, fun hm => hnot (hmember.mpr hm)⟩

end RwLogVerified.RecurrencePlan
