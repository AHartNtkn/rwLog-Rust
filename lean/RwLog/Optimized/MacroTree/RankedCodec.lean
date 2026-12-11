import RwLog.Optimized.MacroTree.SeparatedRules

/-! Decode ranked constructor trees from the ground terms used by rwLog. -/

namespace RwLog.Optimized.MacroTree.Separated.Alphabet

variable {count : Nat}

private theorem spine_properties (term : GTerm) {ctor : Sym} {args : List GTerm}
    (reading : term.spine = some (ctor, args)) :
    term = Term.mk ctor args ∧ ∀ child ∈ args, child.size < term.size := by
  induction term generalizing ctor args with
  | var impossible => cases impossible
  | sym name =>
    simp only [Term.spine, Option.some.injEq, Prod.mk.injEq] at reading
    obtain ⟨rfl, rfl⟩ := reading
    exact ⟨rfl, fun _ absent => (List.not_mem_nil absent).elim⟩
  | app head argument ih _ =>
    cases found : head.spine with
    | none => simp [Term.spine, found] at reading
    | some spine =>
      obtain ⟨name, earlier⟩ := spine
      simp only [Term.spine, found, Option.map_some, Option.some.injEq, Prod.mk.injEq] at reading
      obtain ⟨rfl, rfl⟩ := reading
      have known := ih found
      refine ⟨?_, ?_⟩
      · rw [known.1]
        simp [Term.mk, List.foldl_append]
      · intro child member
        rcases List.mem_append.mp member with inPrefix | last
        · have smaller := known.2 child inPrefix
          simp only [Term.size]
          omega
        · obtain rfl := List.mem_singleton.mp last
          simp only [Term.size]
          omega

def labelFor (alphabet : Alphabet count) (symbol : Sym) : Option (Fin count) :=
  (List.finRange count).find? (fun label => alphabet.symbol label == symbol)

theorem labelFor_sound (alphabet : Alphabet count) (symbol : Sym) {label : Fin count}
    (found : alphabet.labelFor symbol = some label) : alphabet.symbol label = symbol := by
  unfold labelFor at found
  have matched : (fun a => alphabet.symbol a == symbol) label = true := List.find?_some (p := fun a : Fin count => alphabet.symbol a == symbol) (a := label) found
  exact beq_iff_eq.mp matched

theorem labelFor_complete (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol) (label : Fin count) :
    alphabet.labelFor (alphabet.symbol label) = some label := by
  cases searched : alphabet.labelFor (alphabet.symbol label) with
  | none =>
    have absent := List.find?_eq_none.mp searched label (List.mem_finRange label)
    exact (absent BEq.rfl).elim
  | some actual =>
    have same := distinct (alphabet.labelFor_sound _ searched)
    exact congrArg some same

private theorem read_child {A : Type} {n : Nat} {step : Fin n → Option A} {children : Vector A n}
    (built : Vector.ofFnM step = some children) (i : Fin n) : step i = some (children.get i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [Vector.ofFnM_succ] at built
    obtain ⟨initial, haveInitial, suffix⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨last, haveLast, equals⟩ := Option.bind_eq_some_iff.mp suffix
    have values := Option.some.inj equals
    subst children
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change step (Fin.last n) = some ((initial.push last)[n])
      rwa [Vector.getElem_push_eq]
    · change step j.castSucc = some ((initial.push last)[j.val])
      rw [Vector.getElem_push_lt j.isLt]
      exact ih haveInitial j

private theorem build_children {A : Type} {n : Nat} (f : Fin n → A) (g : Fin n → Option A)
    (known : ∀ i, g i = some (f i)) : Vector.ofFnM g = some (Vector.ofFn f) := by
  rw [show g = fun i => some (f i) from funext known]
  exact Vector.ofFnM_pure

private def decodeWithin (alphabet : Alphabet count) : Nat → GTerm → Option (Tree alphabet.arity)
  | 0, _ => none
  | fuel + 1, term => do
    let (ctor, args) ← term.spine
    let label ← alphabet.labelFor ctor
    if rank : args.length = alphabet.arity label then
      let children ← Vector.ofFnM fun i : Fin (alphabet.arity label) =>
        decodeWithin alphabet fuel (args.get (i.cast rank.symm))
      return .node label children.get
    else none

private theorem decodeWithin_sound (alphabet : Alphabet count) {fuel : Nat} {term : GTerm} {tree : Tree alphabet.arity}
    (decoded : decodeWithin alphabet fuel term = some tree) : tree.encode alphabet.symbol = term := by
  induction fuel generalizing term tree with
  | zero => simp [decodeWithin] at decoded
  | succ fuel ih =>
    rw [decodeWithin] at decoded
    obtain ⟨⟨ctor, args⟩, spine, continued⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨label, named, checked⟩ := Option.bind_eq_some_iff.mp continued
    split at checked
    next rank =>
      obtain ⟨children, found, final⟩ := Option.bind_eq_some_iff.mp checked
      obtain rfl := (Option.some.inj final).symm
      have atIndex (i : Fin (alphabet.arity label)) :
          (children.get i).encode alphabet.symbol = args.get (i.cast rank.symm) := ih (read_child found i)
      rw [Tree.encode, Tree.fold_node, alphabet.labelFor_sound ctor named, (spine_properties term spine).1]
      change Term.mk ctor (List.ofFn (fun i => (children.get i).encode alphabet.symbol)) = Term.mk ctor args
      congr 1
      rw [show (fun i => (children.get i).encode alphabet.symbol) = (fun i => args.get (i.cast rank.symm)) from funext atIndex]
      apply List.ext_getElem
      · simpa only [List.length_ofFn] using rank.symm
      · intro i inList inArgs
        simp only [List.getElem_ofFn, List.get_eq_getElem, Fin.val_cast]
    next => contradiction

private theorem term_size_positive (term : GTerm) : 0 < term.size := by
  cases term <;> simp [Term.size]

private theorem decodeWithin_encode (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol)
    (tree : Tree alphabet.arity) (fuel : Nat) (enough : (tree.encode alphabet.symbol).size ≤ fuel) :
    decodeWithin alphabet fuel (tree.encode alphabet.symbol) = some tree := by
  induction tree generalizing fuel with
  | node label children ih =>
    cases fuel with
    | zero => exact False.elim ((Nat.not_lt_of_ge enough) (term_size_positive _))
    | succ fuel =>
      let encoded := List.ofFn (fun i => (children i).encode alphabet.symbol)
      have sourceTerm : (Tree.node label children).encode alphabet.symbol = Term.mk (alphabet.symbol label) encoded :=
        Tree.fold_node _ _ _
      have spine := Term.spine_mk (alphabet.symbol label) encoded
      have childrenLt := (spine_properties (Term.mk (alphabet.symbol label) encoded) spine).2
      rw [sourceTerm] at enough ⊢
      have rank : encoded.length = alphabet.arity label := List.length_ofFn
      simp only [decodeWithin, spine, Option.bind_eq_bind, Option.bind_some,
        alphabet.labelFor_complete distinct label, dite_eq_left rank]
      have atIndex (i : Fin (alphabet.arity label)) : encoded.get (i.cast rank.symm) = (children i).encode alphabet.symbol := by
        simp only [encoded, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
      have exactChildren (i : Fin (alphabet.arity label)) :
          decodeWithin alphabet fuel (encoded.get (i.cast rank.symm)) = some (children i) := by
        rw [atIndex]
        have lt := childrenLt (encoded.get (i.cast rank.symm)) (List.get_mem _ _)
        rw [atIndex] at lt
        exact ih i fuel (by omega)
      rw [build_children children _ exactChildren, Option.bind_some]
      congr 2
      funext i
      exact Vector.getElem_ofFn i.isLt

def decode (alphabet : Alphabet count) (term : GTerm) : Option (Tree alphabet.arity) :=
  decodeWithin alphabet term.size term

theorem decode_sound (alphabet : Alphabet count) {term : GTerm} {tree : Tree alphabet.arity}
    (decoded : alphabet.decode term = some tree) : tree.encode alphabet.symbol = term :=
  decodeWithin_sound alphabet decoded

theorem decode_encode (alphabet : Alphabet count) (distinct : Function.Injective alphabet.symbol) (tree : Tree alphabet.arity) :
    alphabet.decode (tree.encode alphabet.symbol) = some tree :=
  decodeWithin_encode alphabet distinct tree _ (Nat.le_refl _)

private def exampleAlphabet : Alphabet 2 where
  symbol label := if label = 0 then "z" else "pair"
  arity label := if label = 0 then 0 else 2

private def pairOfLeaves : GTerm := Term.mk "pair" [.sym "z", .sym "z"]

#guard (exampleAlphabet.decode pairOfLeaves).any (fun tree => tree.encode exampleAlphabet.symbol == pairOfLeaves)
#guard (exampleAlphabet.decode (Term.mk "pair" [.sym "z"])).isNone
#guard (exampleAlphabet.decode (Term.mk "pair" [.sym "z", .sym "unknown"])).isNone
#guard (exampleAlphabet.decode (Term.mk "z" [.sym "z"])).isNone

end RwLog.Optimized.MacroTree.Separated.Alphabet
