import RwLogVerified.DirectTerm.Views
import RwLog.Optimized.Recurrence

/-! The exact unary family and its finite native membership traversal. -/

namespace RwLogVerified.RecurrenceMembership

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (Node View TermAt HeadAt slice_get_list)

abbrev power {W : Type} (zero successor : Sym) (exponent : Nat) : Term W :=
  RwLog.Optimized.Recurrence.tower successor exponent (.sym zero)

private theorem node_at_var (nodes : Slice Node) (term raw : Usize)
    (read : nodes.val[term.val]? = some (.Var raw)) :
    recurrence.node_at nodes term = .ok (some (.Var raw)) := by
  simp [recurrence.node_at, slice_get_list, bind_ok, read]

private theorem node_at_sym (nodes : Slice Node) (term symbol : Usize)
    (read : nodes.val[term.val]? = some (.Sym symbol)) :
    recurrence.node_at nodes term = .ok (some (.Sym symbol)) := by
  simp [recurrence.node_at, slice_get_list, bind_ok, read]

private theorem node_at_app (nodes : Slice Node) (term function argument : Usize)
    (read : nodes.val[term.val]? = some (.App function argument))
    (precedesF : function.val < term.val) (precedesA : argument.val < term.val) :
    recurrence.node_at nodes term = .ok (some (.App function argument)) := by
  simp [recurrence.node_at, slice_get_list, bind_ok, read, Nat.not_le_of_lt precedesF, Nat.not_le_of_lt precedesA]

private def RightAt (zero successor : Sym) (pattern : Pat) (term budget : Nat) :
    recurrence.Membership → Prop
  | .Member => ∃ exponent, pattern = power zero successor exponent ∧ 2 * exponent + 1 ≤ budget
  | .Outside => ∀ exponent, pattern ≠ power zero successor exponent
  | .Malformed => False
  | .Limit => budget ≤ 2 * term ∧
      ∀ exponent, pattern = power zero successor exponent → budget < 2 * exponent + 1

private theorem RightAt.unary {zero successor : Sym} {pattern : Pat} {term arg budget spent : Nat}
    {answer : recurrence.Membership}
    (read : RightAt zero successor pattern arg budget answer)
    (earlier : arg < term) (used : spent = budget + 2) :
    RightAt zero successor (.app (.sym successor) pattern) term spent answer := by
  cases answer with
  | Member =>
    obtain ⟨n, rfl, enough⟩ := read
    exact ⟨n + 1, rfl, by omega⟩
  | Outside =>
    intro n agrees
    cases n with
    | zero => cases agrees
    | succ n => exact read n (Term.app.inj agrees).2
  | Malformed => exact read
  | Limit =>
    obtain ⟨bounded, low⟩ := read
    refine ⟨by omega, ?_⟩
    intro n agrees
    cases n with
    | zero => cases agrees
    | succ n =>
      have short := low n (Term.app.inj agrees).2
      omega

private theorem right_app_wrong {zero successor : Sym} {f a : Pat} {term budget : Nat}
    (wrong : f ≠ .sym successor) :
    RightAt zero successor (.app f a) term budget .Outside := by
  intro n agrees
  cases n with
  | zero => cases agrees
  | succ n => exact wrong (Term.app.inj agrees).1

private theorem right_no_budget (zero successor : Sym) (pattern : Pat) (term budget : Nat)
    (dry : budget = 0) : RightAt zero successor pattern term budget .Limit := by
  exact ⟨by omega, by intro n _; omega⟩

private theorem right_one_budget {zero successor : Sym} {f a : Pat} {term budget : Nat}
    (nonzero : 0 < term) (one : budget = 1) :
    RightAt zero successor (.app f a) term budget .Limit := by
  refine ⟨by omega, ?_⟩
  intro n agrees
  cases n with
  | zero => cases agrees
  | succ n => omega

private theorem right_spec {nodes : Slice Node} {spell : Nat → Sym} {width : Nat}
    {v : View} {p : Pat} (decoded : TermAt nodes spell width v p)
    (distinct : Function.Injective spell) (claim : recurrence.RecurrenceClaim) (budget : Usize) :
    recurrence.contains_right nodes v.term claim budget ⦃ outcome =>
      RightAt (spell claim.zero.val) (spell claim.successor.val) p v.term.val budget.val outcome ⦄ := by
  induction decoded generalizing budget with
  | @var v slot atVar =>
    obtain ⟨raw, read, _, _⟩ := atVar
    unfold recurrence.contains_right recurrence.contains_right_loop
    rw [loop.eq_1]
    simp only [recurrence.contains_right_loop.body]
    split
    · step with Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac)
      simp only [node_at_var nodes v.term raw read, bind_ok, WP.spec_ok]
      intro n agrees
      cases n <;> cases agrees
    · simp only [bind_ok, WP.spec_ok]
      exact right_no_budget _ _ _ v.term.val budget.val (by scalar_tac)
  | @sym v code root =>
    unfold recurrence.contains_right recurrence.contains_right_loop
    rw [loop.eq_1]
    simp only [recurrence.contains_right_loop.body]
    split
    · rename_i someBudget
      step with Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac)
      simp only [node_at_sym nodes v.term code root, bind_ok]
      split
      · rename_i same
        simp only [bind_ok, WP.spec_ok]
        exact ⟨0, by rw [same]; rfl, by scalar_tac⟩
      · rename_i other
        simp only [bind_ok, WP.spec_ok]
        intro n agrees
        cases n with
        | zero => exact other (UScalar.eq_of_val_eq (distinct (Term.sym.inj agrees)))
        | succ n => cases agrees
    · simp only [bind_ok, WP.spec_ok]
      exact right_no_budget _ _ _ v.term.val budget.val (by scalar_tac)
  | @app v f a fp ap root first _ _ ih =>
    obtain ⟨read, _, _, beforeF, beforeA⟩ := root
    unfold recurrence.contains_right recurrence.contains_right_loop
    rw [loop.eq_1]
    simp only [recurrence.contains_right_loop.body]
    split
    · step with Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac) as ⟨remaining, tick⟩
      simp only [node_at_app nodes v.term f.term a.term read beforeF beforeA, bind_ok]
      split
      · simp only [bind_ok, WP.spec_ok]
        exact right_one_budget (term := v.term.val) (budget := budget.val) (by omega) (by scalar_tac)
      · step with Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac) as ⟨rest, tick'⟩
        cases first with
        | @var _ slot root =>
          obtain ⟨raw, atNode, _, _⟩ := root
          simp only [node_at_var nodes f.term raw atNode, bind_ok, WP.spec_ok]
          exact right_app_wrong (by intro same; cases same)
        | @sym _ code root =>
          simp only [node_at_sym nodes f.term code root, bind_ok]
          split
          · rename_i same
            subst code
            simp only [bind_ok]
            exact WP.spec_mono (ih rest) (fun _ answer => answer.unary beforeA (by scalar_tac))
          · rename_i different
            simp only [bind_ok, WP.spec_ok]
            exact right_app_wrong
              (fun equal => different (UScalar.eq_of_val_eq (distinct (Term.sym.inj equal))))
        | @app _ lf la left right root _ _ =>
          obtain ⟨atNode, _, _, lfPrecedes, laPrecedes⟩ := root
          simp only [node_at_app nodes f.term lf.term la.term atNode lfPrecedes laPrecedes, bind_ok, WP.spec_ok]
          exact right_app_wrong (by intro same; cases same)
    · simp only [bind_ok, WP.spec_ok]
      exact right_no_budget _ _ _ v.term.val budget.val (by scalar_tac)

/-- Exact positive and negative decisions over decoded handles. Running out
of credits stays distinct from a negative answer. With sufficient
credits every well-typed pair has a definitive decision. -/
def ContainsAt (zero successor : Sym) (left right : Pat) (rightHandle budget : Nat) :
    recurrence.Membership → Prop
  | .Member => left = .sym zero ∧
      ∃ exponent, right = power zero successor exponent ∧ 2 * exponent + 2 ≤ budget
  | .Outside => ¬ (left = .sym zero ∧ ∃ exponent, right = power zero successor exponent)
  | .Malformed => False
  | .Limit => budget < 2 * rightHandle + 2 ∧
      ∀ exponent, left = .sym zero → right = power zero successor exponent → budget < 2 * exponent + 2

private theorem ContainsAt.from_right {zero successor : Sym} {right : Pat} {handle budget remaining : Nat}
    {outcome : recurrence.Membership} (tail : RightAt zero successor right handle remaining outcome)
    (counts : budget = remaining + 1) :
    ContainsAt zero successor (.sym zero) right handle budget outcome := by
  cases outcome with
  | Member =>
    obtain ⟨n, exactPower, enough⟩ := tail
    exact ⟨rfl, n, exactPower, by omega⟩
  | Outside =>
    rintro ⟨_, n, exactPower⟩
    exact tail n exactPower
  | Malformed => exact tail
  | Limit =>
    obtain ⟨bounded, low⟩ := tail
    exact ⟨by omega, fun n _ exactPower => by have := low n exactPower; omega⟩

private theorem left_wrong {zero successor : Sym} {left right : Pat} {handle budget : Nat}
    (wrong : left ≠ .sym zero) : ContainsAt zero successor left right handle budget .Outside :=
  fun h => wrong h.1

/-- The public native membership call terminates on every well-typed pair.
At most two reads per right-arena address plus the initial left read are
enough for a definite answer. A member requires exactly one left read,
one bottom-symbol read, and two reads for each successor. -/
theorem contains_spec {nodes : Slice Node} {spell : Nat → Sym} {width : Nat}
    {left right : Usize} {l r : Pat} (leftAt : TermAt nodes spell width ⟨left, 0#usize⟩ l)
    (rightAt : TermAt nodes spell width ⟨right, 0#usize⟩ r)
    (distinct : Function.Injective spell) (claim : recurrence.RecurrenceClaim) (budget : Usize) :
    recurrence.contains nodes left right claim budget ⦃ outcome =>
      ContainsAt (spell claim.zero.val) (spell claim.successor.val) l r right.val budget.val outcome ⦄ := by
  unfold recurrence.contains
  split
  · rename_i dry
    exact (WP.spec_ok _).mpr ⟨by scalar_tac, by intros; scalar_tac⟩
  · cases leftAt with
    | var root =>
      obtain ⟨raw, loaded, _, _⟩ := root
      simp only [node_at_var nodes left raw loaded, bind_ok, WP.spec_ok]
      exact left_wrong (by intro h; cases h)
    | @sym _ symbol root =>
      simp only [node_at_sym nodes left symbol root, bind_ok]
      split
      · rename_i same
        subst symbol
        step with Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac) as ⟨remaining, spend⟩
        exact WP.spec_mono (right_spec rightAt distinct claim remaining)
          (fun _ tail => ContainsAt.from_right tail (by scalar_tac))
      · rename_i other
        exact (WP.spec_ok _).mpr (left_wrong
          (fun equal => other (UScalar.eq_of_val_eq (distinct (Term.sym.inj equal)))))
    | @app _ f a _ _ root _ _ =>
      obtain ⟨load, _, _, beforeF, beforeA⟩ := root
      simp only [node_at_app nodes left f.term a.term load beforeF beforeA, bind_ok, WP.spec_ok]
      exact left_wrong (by intro h; cases h)

theorem power_injective {W : Type} (zero successor : Sym) :
    Function.Injective (power (W := W) zero successor) := by
  intro a
  induction a with
  | zero =>
    intro b same
    cases b with
    | zero => rfl
    | succ b => cases same
  | succ a ih =>
    intro b same
    cases b with
    | zero => cases same
    | succ b => exact congrArg Nat.succ (ih (Term.app.inj same).2)

/-- On a member, the public function returns the shortest exact budget
threshold, independent of how much sharing the arena uses. -/
theorem contains_member_budget {nodes : Slice Node} {spell : Nat → Sym} {width : Nat}
    {left right : Usize} (claim : recurrence.RecurrenceClaim) (exponent : Nat) (budget : Usize)
    (leftAt : TermAt nodes spell width ⟨left, 0#usize⟩ (.sym (spell claim.zero.val)))
    (rightAt : TermAt nodes spell width ⟨right, 0#usize⟩
      (power (spell claim.zero.val) (spell claim.successor.val) exponent))
    (distinct : Function.Injective spell) :
    recurrence.contains nodes left right claim budget ⦃ outcome =>
      outcome = if 2 * exponent + 2 ≤ budget.val then .Member else .Limit ⦄ := by
  apply WP.spec_mono (contains_spec leftAt rightAt distinct claim budget)
  intro answer exactAt
  cases answer with
  | Member =>
    obtain ⟨_, found, same, enough⟩ := exactAt
    obtain rfl := power_injective _ _ same
    simp [enough]
  | Outside => exact (exactAt ⟨rfl, exponent, rfl⟩).elim
  | Malformed => exact exactAt.elim
  | Limit =>
    have below := exactAt.2 exponent rfl rfl
    simp [Nat.not_le_of_lt below]

/-- The physical right handle gives a sufficient budget for a total yes/no
membership decision on typed inputs. -/
theorem contains_decides {nodes : Slice Node} {spell : Nat → Sym} {width : Nat}
    {left right : Usize} {l r : Pat} (leftAt : TermAt nodes spell width ⟨left, 0#usize⟩ l)
    (rightAt : TermAt nodes spell width ⟨right, 0#usize⟩ r)
    (distinct : Function.Injective spell) (claim : recurrence.RecurrenceClaim) (budget : Usize)
    (enough : 2 * right.val + 2 ≤ budget.val) :
    recurrence.contains nodes left right claim budget ⦃ outcome =>
      (outcome = .Member ↔ l = .sym (spell claim.zero.val) ∧
        ∃ n, r = power (spell claim.zero.val) (spell claim.successor.val) n) ∧
      (outcome = .Member ∨ outcome = .Outside) ⦄ := by
  apply WP.spec_mono (contains_spec leftAt rightAt distinct claim budget)
  intro answer exactAt
  cases answer with
  | Member =>
    obtain ⟨same, n, atPower, _⟩ := exactAt
    exact ⟨⟨fun _ => ⟨same, n, atPower⟩, fun _ => rfl⟩, .inl rfl⟩
  | Outside =>
    refine ⟨⟨?_, fun yes => (exactAt yes).elim⟩, .inr rfl⟩
    intro impossible
    cases impossible
  | Malformed => exact exactAt.elim
  | Limit => exact (Nat.not_lt_of_ge enough exactAt.1).elim

private theorem ground_pattern_eq {a b : GTerm} :
    a.rename (Empty.elim : Empty → Nat) = b.rename (Empty.elim : Empty → Nat) ↔ a = b := by
  constructor
  · intro same
    let assignment : Nat → GTerm := fun _ => a
    have recover (t : GTerm) : (t.rename (Empty.elim : Empty → Nat)).bind assignment = t := by
      rw [Term.rename, Term.bind_bind]
      calc
        _ = t.bind .var := Term.bind_congr (fun (x : Empty) _ => Empty.elim x)
        _ = t := Term.bind_var_id t
    simpa only [recover] using congrArg (Term.bind assignment) same
  · rintro rfl
    rfl

private theorem power_ground_pattern (zero successor : Sym) (n : Nat) :
    (power zero successor n : GTerm).rename (Empty.elim : Empty → Nat) = power zero successor n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (Term.app (.sym successor)) ih

/-- The native public operation decides the same ground relation as the
one-step symbolic recurrence descriptor. -/
theorem contains_ground {nodes : Slice Node} {spell : Nat → Sym} {left right : Usize}
    {pair : GTerm × GTerm}
    (leftAt : TermAt nodes spell 0 ⟨left, 0#usize⟩ (pair.1.rename (Empty.elim : Empty → Nat)))
    (rightAt : TermAt nodes spell 0 ⟨right, 0#usize⟩ (pair.2.rename (Empty.elim : Empty → Nat)))
    (distinct : Function.Injective spell) (claim : recurrence.RecurrenceClaim) (budget : Usize)
    (enough : 2 * right.val + 2 ≤ budget.val) :
    recurrence.contains nodes left right claim budget ⦃ outcome =>
      (outcome = .Member ↔ pair ∈ (RwLog.Optimized.Recurrence.Summary.mk 1).pairs
        ⟨spell claim.zero.val, spell claim.successor.val⟩) ∧
      (outcome = .Member ∨ outcome = .Outside) ⦄ := by
  apply WP.spec_mono (contains_decides leftAt rightAt distinct claim budget enough)
  intro outcome ⟨isMember, decides⟩
  refine ⟨isMember.trans ?_, decides⟩
  rw [RwLog.Optimized.Recurrence.pairs_one]
  change (_ ∧ ∃ n, pair.2.rename _ = power _ _ n) ↔
    (pair.1 = .sym _ ∧ ∃ n, pair.2 = power _ _ n)
  rw [← ground_pattern_eq (a := pair.1)]
  refine and_congr_right (fun _ => exists_congr fun n => ?_)
  rw [← power_ground_pattern, ground_pattern_eq]

theorem contains_right_ground {nodes : Slice Node} {spell : Nat → Sym} {right : Usize} {term : GTerm}
    (atTerm : TermAt nodes spell 0 ⟨right, 0#usize⟩ (term.rename (Empty.elim : Empty → Nat)))
    (distinct : Function.Injective spell) (claim : recurrence.RecurrenceClaim) (budget : Usize) :
    recurrence.contains_right nodes right claim budget ⦃ outcome =>
      (outcome = .Member ∨ outcome = .Outside) →
      (outcome = .Member ↔ ∃ n, term = power (spell claim.zero.val) (spell claim.successor.val) n) ⦄ := by
  apply WP.spec_mono (right_spec atTerm distinct claim budget)
  intro answer exactAt decided
  have equalAt (n : Nat) : term.rename (Empty.elim : Empty → Nat) = power
      (spell claim.zero.val) (spell claim.successor.val) n ↔
      term = power (spell claim.zero.val) (spell claim.successor.val) n := by
    rw [← power_ground_pattern, ground_pattern_eq]
  cases answer with
  | Member =>
    obtain ⟨n, h, _⟩ := exactAt
    exact ⟨fun _ => ⟨n, (equalAt n).mp h⟩, fun _ => rfl⟩
  | Outside =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨n, atPower⟩
      exact (exactAt n ((equalAt n).mpr atPower)).elim
  | Malformed | Limit => simp at decided

end RwLogVerified.RecurrenceMembership
