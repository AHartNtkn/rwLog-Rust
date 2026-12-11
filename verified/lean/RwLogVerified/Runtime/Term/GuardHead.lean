import RwLogVerified.Runtime.Term.Model

/-! A bounded scan keeps the original operands when it classifies a guard. -/

open Aeneas Aeneas.Std Result RwLog rwlog_term

namespace RwLogVerified.Runtime.Term.GuardHead

def TermIdAt (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (id : Usize) (t : Pat) : Prop :=
  TermAt nodes symbol width ⟨id, 0#usize⟩ t

def ScanAt (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (constraint : Pat) :
    guard_head.GuardScan → Prop
  | .Root id => TermIdAt nodes symbol width id constraint
  | .Function head arg => ∃ f a, constraint = .app f a ∧
    TermIdAt nodes symbol width head f ∧ TermIdAt nodes symbol width arg a
  | .BinaryHead head left right => ∃ f a b, constraint = .app (.app f a) b ∧
    TermIdAt nodes symbol width head f ∧ TermIdAt nodes symbol width left a ∧
    TermIdAt nodes symbol width right b

def remaining : guard_head.GuardScan → Nat
  | .Root _ => 3
  | .Function _ _ => 2
  | .BinaryHead _ _ _ => 1

def ShapeAt (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (constraint : Pat)
    (scan : guard_head.GuardScan) : guard_head.GuardShape → Prop
  | .Pending continuation => ScanAt nodes symbol width constraint continuation ∧
    remaining continuation < remaining scan
  | .Open => True
  | .Atom code => constraint = .sym (symbol code.val)
  | .Unary code arg => ∃ a, constraint = .app (.sym (symbol code.val)) a ∧
    TermIdAt nodes symbol width arg a
  | .Binary code left right => ∃ a b, constraint = .app (.app (.sym (symbol code.val)) a) b ∧
    TermIdAt nodes symbol width left a ∧ TermIdAt nodes symbol width right b
  | .OverApplied => ∃ f a b c, constraint = .app (.app (.app f a) b) c
  | .Invalid => False

private theorem describe {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat} {id : Usize} {term : Pat}
    (loaded : TermIdAt nodes symbol width id term) :
    ∃ node, nodes.val[id.val]? = some node ∧
      match node with
      | .Var _ => True
      | .Sym code => term = .sym (symbol code.val)
      | .App l r => ∃ a b, term = .app a b ∧ TermIdAt nodes symbol width l a ∧
        TermIdAt nodes symbol width r b ∧ l.val < id.val ∧ r.val < id.val := by
  cases loaded with
  | var root =>
    obtain ⟨slot, atSlot, _, _⟩ := root
    exact ⟨.Var slot, atSlot, trivial⟩
  | sym root => exact ⟨.Sym _, root, rfl⟩
  | @app v l r a b root lhs rhs =>
    obtain ⟨atApp, leftZero, rightZero, leftOlder, rightOlder⟩ := root
    refine ⟨.App l.term r.term, atApp, a, b, rfl, ?_, ?_, leftOlder, rightOlder⟩
    · exact (view_eq (left := l) (right := ⟨l.term, 0#usize⟩) rfl leftZero) ▸ lhs
    · exact (view_eq (left := r) (right := ⟨r.term, 0#usize⟩) rfl rightZero) ▸ rhs

/-- Each credited inspection preserves the remaining scan and lowers its
three-step bound, or delivers the exact shape and intact operand handles. -/
theorem step_spec (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) (constraint : Pat)
    (symbols : Usize) (scan : guard_head.GuardScan)
    (registered : ∀ (id code : Usize), nodes.val[id.val]? = some (.Sym code) → code < symbols)
    (starts : ScanAt nodes symbol width constraint scan) :
    guard_head.step nodes symbols scan ⦃ result => ShapeAt nodes symbol width constraint scan result ⦄ := by
  cases scan with
  | Root id =>
    obtain ⟨node, atNode, shape⟩ := describe starts
    simp only [guard_head.step, slice_get_list, Std.bind_ok, atNode]
    cases node with
    | Var _ => exact (WP.spec_ok _).mpr trivial
    | Sym code =>
      simp only [ite_eq_left (registered id code atNode), WP.spec_ok]
      exact shape
    | App left right =>
      obtain ⟨a, b, eq, leftAt, rightAt, ltL, ltR⟩ := shape
      simp only [ite_eq_left (show left < id from ltL), ite_eq_left (show right < id from ltR), WP.spec_ok]
      exact ⟨⟨a, b, eq, leftAt, rightAt⟩, Nat.lt_succ_self _⟩
  | Function id arg =>
    obtain ⟨f, a, eq, decoded, argument⟩ := starts
    subst constraint
    obtain ⟨node, atNode, shape⟩ := describe decoded
    simp only [guard_head.step, slice_get_list, Std.bind_ok, atNode]
    cases node with
    | Var _ => exact (WP.spec_ok _).mpr trivial
    | Sym code =>
      simp only [ite_eq_left (registered id code atNode), WP.spec_ok]
      exact ⟨a, congrArg (fun head => Term.app head a) shape, argument⟩
    | App left right =>
      obtain ⟨g, b, exactHead, leftAt, rightAt, ltL, ltR⟩ := shape
      simp only [ite_eq_left (show left < id from ltL), ite_eq_left (show right < id from ltR), WP.spec_ok]
      exact ⟨⟨g, b, a, congrArg (fun head => Term.app head a) exactHead, leftAt, rightAt, argument⟩, Nat.lt_succ_self _⟩
  | BinaryHead id left right =>
    obtain ⟨f, a, b, eq, decoded, lhs, rhs⟩ := starts
    subst constraint
    obtain ⟨node, atNode, shape⟩ := describe decoded
    simp only [guard_head.step, slice_get_list, Std.bind_ok, atNode]
    cases node with
    | Var _ => exact (WP.spec_ok _).mpr trivial
    | Sym code =>
      simp only [ite_eq_left (registered id code atNode), WP.spec_ok]
      exact ⟨a, b, congrArg (fun head => Term.app (Term.app head a) b) shape, lhs, rhs⟩
    | App funId arg =>
      obtain ⟨g, c, exactHead, _, _, ltF, ltA⟩ := shape
      simp only [ite_eq_left (show funId < id from ltF), ite_eq_left (show arg < id from ltA), WP.spec_ok]
      exact ⟨g, c, a, b, congrArg (fun head => Term.app (Term.app head a) b) exactHead⟩

end RwLogVerified.Runtime.Term.GuardHead
