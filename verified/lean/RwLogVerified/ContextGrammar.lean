import RwLog.Optimized.ContextGrammar
import RwlogCore.Funs

/-! Refinement of the bounded Rust periodic unary grammar operations. -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog
open alloc.vec (Vec)

namespace RwLogVerified.ContextGrammar

abbrev Symbols := Nat → Sym

def decodePeriod (names : Symbols) (period : Slice U32) (h : 0 < period.val.length) :
    Optimized.ContextGrammar.Period :=
  ⟨(period.val.map fun symbol => names symbol.val).toArray, by simpa⟩

@[simp] theorem decodePeriod_width (names : Symbols) (period : Slice U32)
    (h : 0 < period.val.length) :
    (decodePeriod names period h).width = period.val.length := by
  simp [decodePeriod, Optimized.ContextGrammar.Period.width]

def decodeWindow (w : context_grammar.Window) : Optimized.ContextGrammar.Window :=
  ⟨w.phase.val, w.length.val⟩

def decodeLeaf (names : Symbols) : context_grammar.Leaf → Optimized.ContextGrammar.Leaf
  | .Atom symbol => .atom (names symbol.val)
  | .Variable v => .variable ⟨v.scope.val, v.slot.val⟩

def decodeView (names : Symbols) (p : Optimized.ContextGrammar.Period)
    (v : context_grammar.View) : Optimized.ContextGrammar.View :=
  ⟨p, decodeWindow v.path, decodeLeaf names v.leaf⟩

private theorem width_cast (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  refine UScalar.cast_val_mod_pow_greater_numBits_eq _ _ ?_
  simp only [UScalarTy.Usize_numBits_eq, UScalarTy.U64_numBits_eq]
  cases System.Platform.numBits_eq <;> omega

@[simp] private theorem slice_width (period : Slice U32) :
    (UScalar.cast .U64 (Slice.len period)).val = period.val.length := by
  rw [width_cast]
  scalar_tac

theorem advance_phase_spec (width phase distance : U64) (hw : 0 < width.val) :
    context_grammar.advance_phase width phase distance ⦃ out =>
      out.val = (phase.val + distance.val) % width.val ⦄ := by
  unfold context_grammar.advance_phase
  step with U64.rem_spec phase (y := width) (by omega) as ⟨left, hl⟩
  step with U64.rem_spec distance (y := width) (by omega) as ⟨right, hr⟩
  have hleft : left.val < width.val := hl ▸ Nat.mod_lt _ hw
  have hright : right.val < width.val := hr ▸ Nat.mod_lt _ hw
  step with U64.sub_spec (show left.val ≤ width.val by omega) as ⟨limit, hlim, _⟩
  have hm : (phase.val + distance.val) % width.val = (left.val + right.val) % width.val := by
    rw [Nat.add_mod phase.val distance.val, ← hl, ← hr]
  split
  · rename_i hge
    have hs : limit.val ≤ right.val := by scalar_tac
    step with U64.sub_spec hs as ⟨result, hresult, _⟩
    have hsum : width.val ≤ left.val + right.val := by omega
    rw [hm, Nat.mod_eq_sub_mod hsum, Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i hlt
    have hsmall : left.val + right.val < width.val := by scalar_tac
    step with U64.add_spec (by scalar_tac : left.val + right.val ≤ U64.max) as ⟨result, hresult⟩
    simpa [hm, Nat.mod_eq_of_lt hsmall] using hresult

private theorem read_spec (names : Symbols) (period : Slice U32) (hp : 0 < period.val.length)
    (phase rank : U64) :
    context_grammar.read period phase rank ⦃ result =>
      names result.val = (decodePeriod names period hp).read (phase.val + rank.val) ⦄ := by
  unfold context_grammar.read
  dsimp only [lift]
  let width := UScalar.cast .U64 (Slice.len period)
  have hw : width.val = period.val.length := slice_width period
  step with advance_phase_spec width phase rank (by simpa only [hw] using hp) as ⟨index, hi⟩
  have hindex : index.val < period.val.length := by
    rw [hi, hw]
    exact Nat.mod_lt _ hp
  let idx := UScalar.cast .Usize index
  have hi' : idx.val = index.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq
    have hlen := (Slice.len period).hBounds
    have hsz : (Slice.len period).val = period.val.length := by scalar_tac
    omega
  step with Slice.index_usize_spec period idx (by scalar_tac : idx.val < period.length)
    as ⟨symbol, hs⟩
  unfold Optimized.ContextGrammar.Period.read Optimized.ContextGrammar.Period.phase
  simp only [decodePeriod, List.getElem_toArray, List.getElem_map]
  subst symbol
  have hfinal : (UScalar.cast .Usize index).val =
      (phase.val + rank.val) % period.val.length := by
    rw [show (UScalar.cast .Usize index).val = index.val from hi', hi, slice_width]
  simp [Optimized.ContextGrammar.Period.width, hfinal]

theorem comparison_count_spec (left right length : U64) (hr : 0 < right.val) :
    context_grammar.comparison_count left right length ⦃ count =>
      count.val = min length.val (left.val * right.val) ⦄ := by
  unfold context_grammar.comparison_count
  step with U64.div_spec length (y := right) (by omega) as ⟨limit, hl⟩
  split
  · rename_i hle
    have hs : left.val ≤ length.val / right.val := by scalar_tac
    have hm := (Nat.le_div_iff_mul_le hr).mp hs
    step with U64.mul_spec (by scalar_tac : left.val * right.val ≤ U64.max) as ⟨result, he⟩
    simpa [Nat.min_eq_right hm] using he
  · rename_i hgt
    have hs : ¬ left.val ≤ length.val / right.val := by scalar_tac
    have hm : length.val ≤ left.val * right.val := by
      apply Nat.le_of_not_gt
      exact fun h => hs ((Nat.le_div_iff_mul_le hr).mpr (Nat.le_of_lt h))
    simp [Nat.min_eq_left hm]

private def Matches (a b : Optimized.ContextGrammar.Period) (startA startB limit : Nat) :
    Prop :=
  ∀ i, i < limit → a.read (startA + i) = b.read (startB + i)

private def ComparisonAt (agree : Prop) : context_grammar.Comparison → Prop
  | .Equal => agree
  | .Different => ¬ agree
  | .ComparisonLimit | .EmptyPeriod => False

private theorem compare_loop_spec {names : Symbols} (hn : Function.Injective names)
    (left right : Slice U32) (hl : 0 < left.val.length) (hr : 0 < right.val.length)
    (startA startB count : U64) :
    context_grammar.compare_paths_loop left startA right startB count 0#u64 ⦃ result =>
      ComparisonAt (Matches (decodePeriod names left hl) (decodePeriod names right hr)
        startA.val startB.val count.val) result ⦄ := by
  unfold context_grammar.compare_paths_loop
  refine loop.spec_decr_nat (fun rank : U64 => count.val - rank.val)
    (fun rank => Matches (decodePeriod names left hl) (decodePeriod names right hr)
      startA.val startB.val rank.val) _ _ _ ?_ (by simp [Matches])
  intro rank hprev
  unfold context_grammar.compare_paths_loop.body
  split
  · rename_i hlt
    have hbound : rank.val < count.val := by scalar_tac
    step with read_spec names left hl startA rank as ⟨a, ha⟩
    step with read_spec names right hr startB rank as ⟨b, hb⟩
    split
    · rename_i hne
      simp only [WP.spec_ok, ComparisonAt]
      intro he
      have hs := he rank.val hbound
      rw [← ha, ← hb] at hs
      have hv := hn hs
      have heq : a = b := by scalar_tac
      simp [heq] at hne
    · rename_i he
      have hw : rank.val + 1 ≤ U64.max := by scalar_tac
      step with U64.add_spec (show rank.val + (1#u64).val ≤ U64.max by simpa using hw)
        as ⟨next, hnext⟩
      refine ⟨?_, by scalar_tac⟩
      intro i hi
      by_cases hh : i < rank.val
      · exact hprev i hh
      · have hi' : i = rank.val := by scalar_tac
        subst i
        rw [← ha, ← hb]
        have heq : a.val = b.val := by simpa using he
        rw [heq]
  · rename_i hge
    simp only [WP.spec_ok, ComparisonAt]
    intro i hi
    exact hprev i (by scalar_tac)

private theorem matches_iff (p q : Optimized.ContextGrammar.Period)
    (w z : Optimized.ContextGrammar.Window) (h : w.length = z.length) :
    Matches p q w.phase z.phase (Optimized.ContextGrammar.comparisonCount p q w.length) ↔
      w.spell p = z.spell q := by
  rw [← Optimized.ContextGrammar.Window.same_iff]
  simp [Matches, Optimized.ContextGrammar.Window.same, Optimized.ContextGrammar.comparisonRanks,
    h, List.all_eq_true]

def PathComparison (p q : Optimized.ContextGrammar.Period)
    (w z : Optimized.ContextGrammar.Window) (limit : Nat) : context_grammar.Comparison → Prop
  | .Equal => w.spell p = z.spell q ∧
      Optimized.ContextGrammar.comparisonCount p q w.length ≤ limit
  | .Different => w.spell p ≠ z.spell q
  | .ComparisonLimit => w.length = z.length ∧
      limit < Optimized.ContextGrammar.comparisonCount p q w.length
  | .EmptyPeriod => False

theorem compare_paths_spec {names : Symbols} (hn : Function.Injective names)
    (left right : Slice U32) (hl : 0 < left.val.length) (hr : 0 < right.val.length)
    (w z : context_grammar.Window) (limit : U64) :
    context_grammar.compare_paths left w right z limit ⦃ result =>
      PathComparison (decodePeriod names left hl) (decodePeriod names right hr)
        (decodeWindow w) (decodeWindow z) limit.val result ⦄ := by
  unfold context_grammar.compare_paths
  split
  · rename_i hne
    simp only [WP.spec_ok, PathComparison]
    intro he
    have hs := congrArg List.length he
    simp only [Optimized.ContextGrammar.Window.spell_length, decodeWindow] at hs
    have heq : w.length = z.length := by scalar_tac
    simp [heq] at hne
  · rename_i he
    dsimp only [lift]
    have hz : w.length.val = z.length.val := by scalar_tac
    step with comparison_count_spec (UScalar.cast .U64 (Slice.len left))
      (UScalar.cast .U64 (Slice.len right)) w.length (by simpa using hr) as ⟨count, hc⟩
    have hc' : count.val = Optimized.ContextGrammar.comparisonCount
        (decodePeriod names left hl) (decodePeriod names right hr) w.length.val := by
      simpa [Optimized.ContextGrammar.comparisonCount] using hc
    split
    · simp only [WP.spec_ok, PathComparison]
      refine ⟨hz, ?_⟩
      change limit.val < Optimized.ContextGrammar.comparisonCount _ _ w.length.val
      rw [← hc']
      scalar_tac
    · rename_i hok
      have hlimit : count.val ≤ limit.val := by scalar_tac
      step with compare_loop_spec hn left right hl hr w.phase z.phase count as ⟨out, ho⟩
      rw [hc'] at ho
      have heq := matches_iff (decodePeriod names left hl) (decodePeriod names right hr)
        (decodeWindow w) (decodeWindow z) hz
      cases out with
      | Equal => exact ⟨heq.mp ho, hc' ▸ hlimit⟩
      | Different => exact fun hspell => ho (heq.mpr hspell)
      | EmptyPeriod => exact ho
      | ComparisonLimit => exact False.elim ho

private theorem nonempty_spec (p : Slice U32) (h : 0 < p.val.length) :
    core.slice.Slice.is_empty p ⦃ b => b = false ⦄ := by
  refine WP.spec_mono (core.slice.Slice.is_empty_spec p) ?_
  intro b hb
  cases b
  · rfl
  · have hz : p.val.length = 0 := by simpa [Slice.length] using hb
    omega

private theorem same_leaf_spec {names : Symbols} (hn : Function.Injective names)
    (left right : context_grammar.Leaf) :
    context_grammar.same_leaf left right ⦃ b =>
      b = true ↔ decodeLeaf names left = decodeLeaf names right ⦄ := by
  cases left <;> cases right <;> simp only [context_grammar.same_leaf, decodeLeaf, WP.spec_ok]
  · simp only [decide_eq_true_eq, Optimized.ContextGrammar.Leaf.atom.injEq]
    constructor
    · intro h
      simp [h]
    · intro h
      have hh := hn h
      scalar_tac
  · simp
  · simp
  · split
    · rename_i hscope
      simp only [WP.spec_ok, decide_eq_true_eq, Optimized.ContextGrammar.Leaf.variable.injEq,
        Optimized.TermView.ScopedVar.mk.injEq]
      constructor
      · intro he
        simp [hscope, he]
      · rintro ⟨_, hh⟩
        scalar_tac
    · rename_i hscope
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff,
        Optimized.ContextGrammar.Leaf.variable.injEq, Optimized.TermView.ScopedVar.mk.injEq]
      rintro ⟨he, _⟩
      apply hscope
      scalar_tac

private theorem denote_eq_iff (names : Symbols) (p q : Optimized.ContextGrammar.Period)
    (left right : context_grammar.View) :
    (decodeView names p left).denote = (decodeView names q right).denote ↔
      decodeLeaf names left.leaf = decodeLeaf names right.leaf ∧
      (decodeWindow left.path).spell p = (decodeWindow right.path).spell q := by
  rw [← Optimized.ContextGrammar.View.same_iff]
  simp [Optimized.ContextGrammar.View.same, Optimized.ContextGrammar.Window.same_iff, decodeView]

def ViewComparison (names : Symbols) (p q : Optimized.ContextGrammar.Period)
    (left right : context_grammar.View) (limit : Nat) : context_grammar.Comparison → Prop
  | .Equal => (decodeView names p left).denote = (decodeView names q right).denote ∧
      Optimized.ContextGrammar.comparisonCount p q left.path.length.val ≤ limit
  | .Different => (decodeView names p left).denote ≠ (decodeView names q right).denote
  | .ComparisonLimit => decodeLeaf names left.leaf = decodeLeaf names right.leaf ∧
      left.path.length.val = right.path.length.val ∧
      limit < Optimized.ContextGrammar.comparisonCount p q left.path.length.val
  | .EmptyPeriod => False

/-- Every completed comparison is exact. A comparison limit certifies that the
    periodic comparison schedule exceeds the supplied bound. -/
theorem same_spec {names : Symbols} (hn : Function.Injective names)
    (left_period right_period : Slice U32)
    (hl : 0 < left_period.val.length) (hr : 0 < right_period.val.length)
    (left right : context_grammar.View) (limit : U64) :
    context_grammar.same left_period left right_period right limit ⦃ result =>
      ViewComparison names (decodePeriod names left_period hl) (decodePeriod names right_period hr)
        left right limit.val result ⦄ := by
  unfold context_grammar.same
  step with nonempty_spec left_period hl as ⟨b, hb⟩
  simp only [hb, Bool.false_eq_true, ite_false]
  step with nonempty_spec right_period hr as ⟨b', hb'⟩
  simp only [hb', Bool.false_eq_true, ite_false]
  step with same_leaf_spec hn left.leaf right.leaf as ⟨agree, hmatches⟩
  split
  · rename_i hm
    have hf := hmatches.mp hm
    step with compare_paths_spec hn left_period right_period hl hr left.path right.path limit
      as ⟨result, hs⟩
    cases result with
    | Equal => exact ⟨(denote_eq_iff names _ _ _ _).mpr ⟨hf, hs.1⟩, hs.2⟩
    | Different => exact fun h => hs ((denote_eq_iff names _ _ _ _).mp h).2
    | ComparisonLimit => exact ⟨hf, hs⟩
    | EmptyPeriod => exact hs
  · rename_i hf
    simp only [WP.spec_ok, ViewComparison]
    exact fun h => hf (hmatches.mpr ((denote_eq_iff names _ _ _ _).mp h).1)

private theorem drop_prefix_spec (p : Optimized.ContextGrammar.Period)
    (width : U64) (hw : width.val = p.width) (target : context_grammar.View) (len : U64)
    (h : len.val ≤ target.path.length.val) :
    context_grammar.drop_prefix width target len ⦃ out =>
      decodeWindow out.path = (decodeWindow target.path).drop p len.val ∧
      out.leaf = target.leaf ⦄ := by
  unfold context_grammar.drop_prefix
  step with advance_phase_spec width target.path.phase len (by simpa [hw, Optimized.ContextGrammar.Period.width] using p.nonempty)
    as ⟨phase, hphase⟩
  step with U64.sub_spec h as ⟨length, hlen, _⟩
  simp [decodeWindow, Optimized.ContextGrammar.Window.drop,
    Optimized.ContextGrammar.Period.phase, hphase, hlen, hw]

def ResidualAt (p q : Optimized.ContextGrammar.Period)
    (front : context_grammar.Window) (target : context_grammar.View) (limit : Nat) :
    context_grammar.Residual → Prop
  | .Match out =>
    (decodeWindow front).prefixResidual p q (decodeWindow target.path) =
      some (decodeWindow out.path) ∧ out.leaf = target.leaf
  | .NoMatch => (decodeWindow front).prefixResidual p q (decodeWindow target.path) = none
  | .ComparisonLimit => front.length.val ≤ target.path.length.val ∧
      limit < Optimized.ContextGrammar.comparisonCount p q front.length.val
  | .EmptyPeriod => False

theorem prefix_residual_spec {names : Symbols} (hn : Function.Injective names)
    (prefix_period target_period : Slice U32)
    (hp : 0 < prefix_period.val.length) (ht : 0 < target_period.val.length)
    (front : context_grammar.Window) (target : context_grammar.View) (limit : U64) :
    context_grammar.prefix_residual prefix_period front target_period target limit ⦃ result =>
      ResidualAt (decodePeriod names prefix_period hp) (decodePeriod names target_period ht)
        front target limit.val result ⦄ := by
  unfold context_grammar.prefix_residual
  step with nonempty_spec prefix_period hp as ⟨b, hb⟩
  simp only [hb, Bool.false_eq_true, ite_false]
  step with nonempty_spec target_period ht as ⟨b', hb'⟩
  simp only [hb', Bool.false_eq_true, ite_false]
  split
  · rename_i hgt
    have ho : ¬ front.length.val ≤ target.path.length.val := by scalar_tac
    simp [ResidualAt, Optimized.ContextGrammar.Window.prefixResidual, decodeWindow, ho]
  · rename_i hle
    have hs : front.length.val ≤ target.path.length.val := by scalar_tac
    let renamed := { front with phase := target.path.phase }
    step with compare_paths_spec hn prefix_period target_period hp ht front renamed limit
      as ⟨result, ho⟩
    let p := decodePeriod names prefix_period hp
    let q := decodePeriod names target_period ht
    cases result with
    | Equal =>
      dsimp only [lift]
      step with drop_prefix_spec q (UScalar.cast .U64 (Slice.len target_period))
        (by simp [q]) target front.length hs
        as ⟨out, hdrop, hleaf⟩
      simp only [ResidualAt]
      refine ⟨?_, hleaf⟩
      have hm := (Optimized.ContextGrammar.Window.same_iff p q (decodeWindow front)
        (decodeWindow renamed)).mpr ho.1
      change (decodeWindow front).prefixResidual p q (decodeWindow target.path) =
        some (decodeWindow out.path)
      rw [hdrop]
      unfold Optimized.ContextGrammar.Window.prefixResidual
      change (if decide (front.length.val ≤ target.path.length.val) &&
        (decodeWindow front).same p q (decodeWindow renamed) then _ else _) = _
      simp only [hs, hm, decide_true, Bool.true_and, ite_true]
      rfl
    | Different =>
      simp only [WP.spec_ok, ResidualAt]
      have hm : (decodeWindow front).same p q (decodeWindow renamed) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun h => ho ((Optimized.ContextGrammar.Window.same_iff _ _ _ _).mp h)
      change (decodeWindow front).prefixResidual p q (decodeWindow target.path) = none
      unfold Optimized.ContextGrammar.Window.prefixResidual
      change (if decide (front.length.val ≤ target.path.length.val) &&
        (decodeWindow front).same p q (decodeWindow renamed) then _ else _) = _
      simp [hm]
    | ComparisonLimit => simp only [WP.spec_ok, ResidualAt]; exact ⟨hs, ho.2⟩
    | EmptyPeriod => exact False.elim ho

private def JoinAt (p : Optimized.ContextGrammar.Period) (l r : Optimized.ContextGrammar.Window) :
    core.result.Result context_grammar.Window context_grammar.LowerError → Prop
  | .Ok w => l.join p r = some (decodeWindow w)
  | .Err .NonPeriodic => l.join p r = none
  | .Err .LengthOverflow => ∃ w, l.join p r = some w ∧ U64.max < w.length
  | .Err _ => False

private theorem join_spec (p : Optimized.ContextGrammar.Period)
    (width : U64) (hw : width.val = p.width) (l r : context_grammar.Window) :
    context_grammar.join width l r ⦃ out => JoinAt p (decodeWindow l) (decodeWindow r) out ⦄ := by
  unfold context_grammar.join
  split
  · rename_i h
    have hz : l.length.val = 0 := by scalar_tac
    simp [JoinAt, Optimized.ContextGrammar.Window.join, decodeWindow, hz]
  · rename_i hl
    have hl' : l.length.val ≠ 0 := by scalar_tac
    split
    · rename_i h
      have hz : r.length.val = 0 := by scalar_tac
      simp [JoinAt, Optimized.ContextGrammar.Window.join, decodeWindow, hl', hz]
    · rename_i hr
      have hr' : r.length.val ≠ 0 := by scalar_tac
      have hp : 0 < width.val := hw.symm ▸ p.nonempty
      step with advance_phase_spec width l.phase l.length hp as ⟨next, hn⟩
      step with U64.rem_spec r.phase (y := width) (by omega) as ⟨start, hs⟩
      split
      · rename_i hne
        have hd : next.val ≠ start.val := by
          intro he
          have hEq : next = start := by scalar_tac
          simp [hEq] at hne
        rw [hn, hs, hw] at hd
        simp [JoinAt, Optimized.ContextGrammar.Window.join, Optimized.ContextGrammar.Period.phase,
          decodeWindow, hl', hr', hd]
      · rename_i hsame
        have hv : next.val = start.val := by simpa using hsame
        rw [hn, hs, hw] at hv
        have hm : core.num.U64.MAX.val = U64.max := by
          simp [core.num.U64.MAX, U64.rMax, U64.max_eq]
        step with U64.sub_spec (show r.length.val ≤ core.num.U64.MAX.val by scalar_tac)
          as ⟨limit, hlimit, _⟩
        split
        · rename_i hgt
          have ho : U64.max < l.length.val + r.length.val := by scalar_tac
          simp [JoinAt, Optimized.ContextGrammar.Window.join, Optimized.ContextGrammar.Period.phase,
            decodeWindow, hl', hr', hv, ho]
        · rename_i hle
          have hb : l.length.val + r.length.val ≤ U64.max := by scalar_tac
          step with U64.add_spec hb as ⟨len, hlen⟩
          simp [JoinAt, Optimized.ContextGrammar.Window.join, Optimized.ContextGrammar.Period.phase,
            decodeWindow, hl', hr', hv, hlen]

def decodeRule (names : Symbols) : context_grammar.Rule → Optimized.ContextGrammar.Rule
  | .Hole => .hole
  | .Literal phase symbols => .literal phase.val (symbols.val.map fun symbol => names symbol.val)
  | .Join left right => .join left.val right.val

def decodeTable (windows : List context_grammar.Window) : Array Optimized.ContextGrammar.Window :=
  (windows.map decodeWindow).toArray

def RowAt (p : Optimized.ContextGrammar.Period) (row : Optimized.ContextGrammar.Rule)
    (earlier : Array Optimized.ContextGrammar.Window) :
    core.result.Result context_grammar.Window context_grammar.LowerError → Prop
  | .Ok w => row.lower p earlier = some (decodeWindow w)
  | .Err .InvalidReference | .Err .NonPeriodic => row.lower p earlier = none
  | .Err .LengthOverflow => ∃ w, row.lower p earlier = some w ∧ U64.max < w.length
  | .Err .EmptyPeriod | .Err .RecordLimit => False

private def LiteralMatches (p : Optimized.ContextGrammar.Period) (names : Symbols)
    (phase : Nat) (symbols : List U32) (limit : Nat) : Prop :=
  ∀ i (hi : i < symbols.length), i < limit → p.read (phase + i) = names symbols[i].val

private theorem literal_matches_iff (p : Optimized.ContextGrammar.Period) (names : Symbols)
    (phase : Nat) (symbols : List U32) :
    LiteralMatches p names phase symbols symbols.length ↔
      ({ phase := p.phase phase, length := symbols.length } : Optimized.ContextGrammar.Window).spell p =
        symbols.map (fun symbol => names symbol.val) := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hs : i < symbols.length := by simpa using hj
    simp only [Optimized.ContextGrammar.Window.spell_get, List.getElem_map]
    simpa [Optimized.ContextGrammar.Period.read, Optimized.ContextGrammar.Period.phase,
      Nat.mod_add_mod] using h i hs hs
  · intro h i hi _
    have hEq := congrArg (fun xs : List Sym => xs[i]?) h
    have hl : i < (({ phase := p.phase phase, length := symbols.length } :
        Optimized.ContextGrammar.Window).spell p).length := by simpa
    have hr : i < (symbols.map fun symbol => names symbol.val).length := by simpa
    simp only [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr, Option.some.injEq,
      Optimized.ContextGrammar.Window.spell_get, List.getElem_map] at hEq
    simpa [Optimized.ContextGrammar.Period.read, Optimized.ContextGrammar.Period.phase,
      Nat.mod_add_mod] using hEq

private theorem literal_loop_spec {names : Symbols} (hn : Function.Injective names)
    (period : Slice U32) (hp : 0 < period.val.length) (phase : U64)
    (symbols : Vec U32) (earlier : Array Optimized.ContextGrammar.Window) :
    context_grammar.lower_row_loop period phase symbols 0#usize ⦃ out =>
      RowAt (decodePeriod names period hp)
        (decodeRule names (.Literal phase symbols)) earlier out ⦄ := by
  let p := decodePeriod names period hp
  unfold context_grammar.lower_row_loop
  refine loop.spec_decr_nat (fun rank : Usize => symbols.val.length - rank.val)
    (fun rank => LiteralMatches p names phase.val symbols.val rank.val) _ _ _ ?_
    (by simp [LiteralMatches])
  intro rank hprev
  unfold context_grammar.lower_row_loop.body
  dsimp only
  split
  · rename_i hlt
    have hi : rank.val < symbols.val.length := by scalar_tac
    step with Vec.index_usize_spec symbols rank hi as ⟨symbol, hsymbol⟩
    dsimp only [lift]
    step with read_spec names period hp phase (UScalar.cast .U64 rank) as ⟨expected, he⟩
    rw [width_cast] at he
    split
    · rename_i hne
      simp only [WP.spec_ok, RowAt, decodeRule, Optimized.ContextGrammar.Rule.lower]
      have hbad : ¬ LiteralMatches p names phase.val symbols.val symbols.val.length := by
        intro h
        have hnEq := h rank.val hi hi
        rw [← he, ← hsymbol] at hnEq
        have hv := hn hnEq
        have hEq : symbol = expected := by scalar_tac
        simp [hEq] at hne
      have hend := mt (literal_matches_iff p names phase.val symbols.val).mpr hbad
      simp [show ¬ (({ phase := p.phase phase.val, length := symbols.val.length } :
        Optimized.ContextGrammar.Window).spell p =
          symbols.val.map fun symbol => names symbol.val) from hend, p]
    · rename_i hEq
      have hnext : rank.val + (1#usize).val ≤ Usize.max := by scalar_tac
      step with Usize.add_spec hnext as ⟨next, hnew⟩
      refine ⟨?_, by scalar_tac⟩
      intro i hib hik
      by_cases h : i < rank.val
      · exact hprev i hib h
      · have hj : i = rank.val := by scalar_tac
        subst i
        rw [← he, ← hsymbol]
        have hv : symbol.val = expected.val := by simpa using hEq
        rw [hv]
  · rename_i hge
    dsimp only [lift]
    let width := UScalar.cast .U64 (Slice.len period)
    have hwidth : width.val = period.val.length := by simp [width]
    step with U64.rem_spec phase (y := width) (by omega) as ⟨phase', hphase⟩
    have hliteral : LiteralMatches p names phase.val symbols.val symbols.val.length :=
      fun i hi _ => hprev i hi (by scalar_tac)
    have hs := (literal_matches_iff p names phase.val symbols.val).mp hliteral
    have heq : phase'.val = p.phase phase.val := by
      rw [hphase, hwidth]
      simp [p, Optimized.ContextGrammar.Period.phase]
    have hsize : (UScalar.cast .U64 (Vec.len symbols)).val = symbols.val.length := by
      rw [width_cast]
      scalar_tac
    simp [RowAt, decodeRule, Optimized.ContextGrammar.Rule.lower, decodeWindow,
      hsize, heq, hs, p]

private theorem look_decodeTable (table : List context_grammar.Window) (index : Nat) :
    (decodeTable table)[index]? = table[index]?.map decodeWindow := by
  simp [decodeTable]

private theorem lower_row_spec {names : Symbols} (hn : Function.Injective names)
    (period : Slice U32) (hp : 0 < period.val.length) (row : context_grammar.Rule)
    (earlier : Slice context_grammar.Window) :
    context_grammar.lower_row period row earlier ⦃ out =>
      RowAt (decodePeriod names period hp) (decodeRule names row) (decodeTable earlier.val) out ⦄ := by
  let p := decodePeriod names period hp
  cases row with
  | Hole => simp [context_grammar.lower_row, RowAt, decodeRule, decodeWindow,
      Optimized.ContextGrammar.Rule.lower]
  | Literal phase symbols =>
    simpa [context_grammar.lower_row] using literal_loop_spec hn period hp phase symbols
      (decodeTable earlier.val)
  | Join left right =>
    unfold context_grammar.lower_row
    dsimp only
    split
    · rename_i h
      have hl : earlier.val.length ≤ left.val := by scalar_tac
      simp [RowAt, decodeRule, Optimized.ContextGrammar.Rule.lower, look_decodeTable,
        List.getElem?_eq_none hl]
    · rename_i h
      have hl : left.val < earlier.val.length := by scalar_tac
      split
      · rename_i hh
        have hr : earlier.val.length ≤ right.val := by scalar_tac
        simp [RowAt, decodeRule, Optimized.ContextGrammar.Rule.lower, look_decodeTable,
          List.getElem?_eq_getElem hl, List.getElem?_eq_none hr]
      · rename_i hh
        have hr : right.val < earlier.val.length := by scalar_tac
        dsimp only [lift]
        step with Slice.index_usize_spec earlier left hl as ⟨l, hel⟩
        step with Slice.index_usize_spec earlier right hr as ⟨r, her⟩
        step with join_spec p (UScalar.cast .U64 (Slice.len period)) (by simp [p]) l r
          as ⟨out, ho⟩
        have h1 : (decodeTable earlier.val)[left.val]? = some (decodeWindow l) := by
          simp [look_decodeTable, List.getElem?_eq_getElem hl, hel]
        have h2 : (decodeTable earlier.val)[right.val]? = some (decodeWindow r) := by
          simp [look_decodeTable, List.getElem?_eq_getElem hr, her]
        have hSource : (decodeRule names (.Join left right)).lower p (decodeTable earlier.val) =
            (decodeWindow l).join p (decodeWindow r) := by
          simp [decodeRule, Optimized.ContextGrammar.Rule.lower, h1, h2]
        change RowAt p (decodeRule names (.Join left right)) (decodeTable earlier.val) out
        cases out with
        | Ok item => simpa [RowAt, JoinAt, hSource] using ho
        | Err err =>
          cases err with
          | InvalidReference => exact False.elim ho
          | EmptyPeriod | RecordLimit => exact ho
          | NonPeriodic | LengthOverflow => simpa [RowAt, JoinAt, hSource] using ho

inductive OverflowAt (p : Optimized.ContextGrammar.Period) :
    List Optimized.ContextGrammar.Rule → Array Optimized.ContextGrammar.Window → Prop
  | first {row rows earlier window}
      (hrow : row.lower p earlier = some window) (hlength : U64.max < window.length) :
      OverflowAt p (row :: rows) earlier
  | later {row rows earlier window}
      (hrow : row.lower p earlier = some window)
      (hrest : OverflowAt p rows (earlier.push window)) :
      OverflowAt p (row :: rows) earlier

private def LowerFromAt (p : Optimized.ContextGrammar.Period)
    (rows : List Optimized.ContextGrammar.Rule) (earlier : Array Optimized.ContextGrammar.Window) :
    core.result.Result (Vec context_grammar.Window) context_grammar.LowerError → Prop
  | .Ok out => Optimized.ContextGrammar.runRows
      (Optimized.ContextGrammar.Rule.lower p) rows earlier = some (decodeTable out.val)
  | .Err .InvalidReference | .Err .NonPeriodic =>
      Optimized.ContextGrammar.runRows (Optimized.ContextGrammar.Rule.lower p) rows earlier = none
  | .Err .LengthOverflow => OverflowAt p rows earlier
  | .Err .EmptyPeriod | .Err .RecordLimit => False

private theorem lowerFromAt_next (p : Optimized.ContextGrammar.Period)
    (row : Optimized.ContextGrammar.Rule) (rows : List Optimized.ContextGrammar.Rule)
    (earlier : Array Optimized.ContextGrammar.Window)
    (win : Optimized.ContextGrammar.Window) (h : row.lower p earlier = some win)
    {out : core.result.Result (Vec context_grammar.Window) context_grammar.LowerError}
    (hs : LowerFromAt p rows (earlier.push win) out) :
    LowerFromAt p (row :: rows) earlier out := by
  cases out with
  | Ok answer => simpa [LowerFromAt, Optimized.ContextGrammar.runRows, h] using hs
  | Err e =>
    cases e
    · exact hs
    · exact hs
    · simpa [LowerFromAt, Optimized.ContextGrammar.runRows, h] using hs
    · simpa [LowerFromAt, Optimized.ContextGrammar.runRows, h] using hs
    · exact .later h hs

private theorem decodeTable_push (xs : List context_grammar.Window) (w : context_grammar.Window) :
    decodeTable (xs ++ [w]) = (decodeTable xs).push (decodeWindow w) := by
  simp [decodeTable]

private theorem lower_loop_spec {names : Symbols} (hn : Function.Injective names)
    (period : Slice U32) (hp : 0 < period.val.length) (rules : Slice context_grammar.Rule) :
    context_grammar.lower_loop period rules (Vec.new context_grammar.Window) 0#usize ⦃ out =>
      LowerFromAt (decodePeriod names period hp) (rules.val.map (decodeRule names)) #[] out ⦄ := by
  let p := decodePeriod names period hp
  let rows := rules.val.map (decodeRule names)
  unfold context_grammar.lower_loop
  refine loop.spec_decr_nat (fun state : Vec context_grammar.Window × Usize =>
    rules.val.length - state.2.val)
    (fun state => state.1.val.length = state.2.val ∧ state.2.val ≤ rules.val.length ∧
      ∀ out, LowerFromAt p (rows.drop state.2.val) (decodeTable state.1.val) out →
        LowerFromAt p rows #[] out)
    _ _ _ ?_ ?_
  · rintro ⟨earlier, index⟩ ⟨hsize, hbound, hpost⟩
    unfold context_grammar.lower_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : index.val < rules.val.length := by scalar_tac
      step with Slice.index_usize_spec rules index hi as ⟨raw, hraw⟩
      step with lower_row_spec hn period hp raw earlier.deref as ⟨result, hresult⟩
      simp only [Vec.deref, Slice.from_val] at hresult
      have hj : index.val < rows.length := by simpa [rows]
      have hrow : rows[index.val] = decodeRule names raw := by
        simpa [rows] using congrArg (decodeRule names) hraw.symm
      have hsplit : rows.drop index.val = decodeRule names raw :: rows.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons hj, hrow]
      cases result with
      | Ok win =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        have hj' : earlier.val.length < Usize.max := by scalar_tac
        step with Vec.push_spec earlier win hj' as ⟨next, hnext⟩
        have hidx : index.val + (1#usize).val ≤ Usize.max := by scalar_tac
        step with Usize.add_spec hidx as ⟨index', hindex⟩
        refine ⟨by simp [hnext, hindex, hsize], by scalar_tac, ?_, by scalar_tac⟩
        intro out ho
        apply hpost
        rw [hsplit]
        apply lowerFromAt_next p _ _ _ _ hresult
        have he : index'.val = index.val + 1 := by scalar_tac
        rwa [he, hnext, decodeTable_push] at ho
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        step with core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
          (Vec context_grammar.Window) (core.convert.FromSame context_grammar.LowerError) e e rfl
          as ⟨bad, hbad⟩
        subst bad
        apply hpost
        rw [hsplit]
        cases e with
        | EmptyPeriod | RecordLimit => exact False.elim hresult
        | NonPeriodic | InvalidReference =>
          simp [LowerFromAt, Optimized.ContextGrammar.runRows, show
            (decodeRule names raw).lower p (decodeTable earlier.val) = none from hresult]
        | LengthOverflow =>
          obtain ⟨win, hwin, hlarge⟩ := hresult
          exact .first hwin hlarge
    · rename_i hge
      simp only [WP.spec_ok]
      apply hpost
      have hz : rows.length ≤ index.val := by simp [rows]; scalar_tac
      simp [LowerFromAt, List.drop_eq_nil_of_le hz, Optimized.ContextGrammar.runRows]
  · simp [Vec.new, decodeTable]

def LowerAt (p : Optimized.ContextGrammar.Period) (rows : List Optimized.ContextGrammar.Rule)
    (limit : Nat) : core.result.Result (Vec context_grammar.Window) context_grammar.LowerError → Prop
  | .Ok out => Optimized.ContextGrammar.lower p rows = some (decodeTable out.val)
  | .Err .RecordLimit => limit < rows.length
  | .Err .InvalidReference | .Err .NonPeriodic => Optimized.ContextGrammar.lower p rows = none
  | .Err .LengthOverflow => OverflowAt p rows #[]
  | .Err .EmptyPeriod => False

/-- Each successful row represents its exact Lean grammar window. The loop
    visits only previous references, while excessive depths remain an explicit
    resource outcome on an otherwise successful row. -/
theorem lower_spec {names : Symbols} (hn : Function.Injective names)
    (period : Slice U32) (hp : 0 < period.val.length)
    (rules : Slice context_grammar.Rule) (limit : Usize) :
    context_grammar.lower period rules limit ⦃ out =>
      LowerAt (decodePeriod names period hp) (rules.val.map (decodeRule names)) limit.val out ⦄ := by
  unfold context_grammar.lower
  step with nonempty_spec period hp as ⟨empty, he⟩
  simp only [he, Bool.false_eq_true, ite_false]
  split
  · rename_i h
    simp only [WP.spec_ok, LowerAt, List.length_map]
    scalar_tac
  · step with lower_loop_spec hn period hp rules as ⟨out, ho⟩
    cases out with
    | Ok answer => exact ho
    | Err e =>
      cases e with
      | RecordLimit => exact False.elim ho
      | EmptyPeriod | InvalidReference | NonPeriodic | LengthOverflow => exact ho

def decodeHead (names : Symbols) : context_grammar.Head →
    Sum Sym Optimized.ContextGrammar.Leaf
  | .Constructor symbol => .inl (names symbol.val)
  | .Leaf leaf => .inr (decodeLeaf names leaf)

def RankAt (names : Symbols) (p : Optimized.ContextGrammar.Period)
    (v : context_grammar.View) (rank : Nat) :
    core.result.Result (Option context_grammar.Head) context_grammar.PeriodError → Prop
  | .Ok head => head.map (decodeHead names) = (decodeView names p v).atRank rank
  | .Err _ => False

theorem at_rank_spec (names : Symbols) (period : Slice U32) (hp : 0 < period.val.length)
    (v : context_grammar.View) (rank : U64) :
    context_grammar.at_rank period v rank ⦃ out =>
      RankAt names (decodePeriod names period hp) v rank.val out ⦄ := by
  unfold context_grammar.at_rank
  step with nonempty_spec period hp as ⟨empty, he⟩
  simp only [he, Bool.false_eq_true, ite_false]
  split
  · rename_i hlt
    have hl : rank.val < v.path.length.val := by scalar_tac
    have hn : rank.val ≠ v.path.length.val := by omega
    step with read_spec names period hp v.path.phase rank as ⟨symbol, hsymbol⟩
    simp [RankAt, decodeHead, decodeView, decodeWindow, Optimized.ContextGrammar.View.atRank,
      Optimized.ContextGrammar.Window.atRank, hl, hn, hsymbol]
  · rename_i hge
    have hn : ¬rank.val < v.path.length.val := by scalar_tac
    split
    · rename_i heq
      have hs : rank.val = v.path.length.val := by scalar_tac
      simp [RankAt, decodeHead, decodeView, decodeWindow, Optimized.ContextGrammar.View.atRank, hs]
    · rename_i hne
      have hs : rank.val ≠ v.path.length.val := by scalar_tac
      simp [RankAt, decodeView, decodeWindow, Optimized.ContextGrammar.View.atRank,
        Optimized.ContextGrammar.Window.atRank, hn, hs]

theorem root_spec (names : Symbols) (period : Slice U32) (hp : 0 < period.val.length)
    (v : context_grammar.View) :
    context_grammar.root period v ⦃ out =>
      match out with
      | .Ok head => head.map (decodeHead names) = some (decodeView names (decodePeriod names period hp) v).root
      | .Err _ => False ⦄ := by
  unfold context_grammar.root
  step with at_rank_spec names period hp v 0#u64 as ⟨out, ho⟩
  cases out with
  | Err e => exact ho
  | Ok head =>
    change head.map (decodeHead names) = _ at ho
    change head.map (decodeHead names) = _
    rw [ho]
    by_cases h : v.path.length.val = 0
    · simp [Optimized.ContextGrammar.View.atRank, Optimized.ContextGrammar.View.root,
        Optimized.ContextGrammar.Window.root, Optimized.ContextGrammar.Window.atRank,
        decodeView, decodeWindow, h]
    · have hp' : 0 < v.path.length.val := by omega
      have hn : 0 ≠ v.path.length.val := Ne.symm h
      simp [Optimized.ContextGrammar.View.atRank, Optimized.ContextGrammar.View.root,
        Optimized.ContextGrammar.Window.root, Optimized.ContextGrammar.Window.atRank,
        decodeView, decodeWindow, hp', hn]

def ChildAt (names : Symbols) (p : Optimized.ContextGrammar.Period) (v : context_grammar.View) :
    core.result.Result (Option context_grammar.View) context_grammar.PeriodError → Prop
  | .Ok child => child.map (decodeView names p) = (decodeView names p v).child
  | .Err _ => False

theorem child_spec (names : Symbols) (period : Slice U32) (hp : 0 < period.val.length)
    (v : context_grammar.View) :
    context_grammar.child period v ⦃ out => ChildAt names (decodePeriod names period hp) v out ⦄ := by
  let p := decodePeriod names period hp
  unfold context_grammar.child
  step with nonempty_spec period hp as ⟨empty, he⟩
  simp only [he, Bool.false_eq_true, ite_false]
  split
  · rename_i hz
    have hl : v.path.length.val = 0 := by scalar_tac
    simp [ChildAt, decodeView, decodeWindow, Optimized.ContextGrammar.View.child,
      Optimized.ContextGrammar.Window.child, hl]
  · rename_i hn
    have h : (1#u64).val ≤ v.path.length.val := by scalar_tac
    have hz : (decodeWindow v.path).length ≠ 0 := by
      change v.path.length.val ≠ 0
      scalar_tac
    dsimp only [lift]
    step with drop_prefix_spec p (UScalar.cast .U64 (Slice.len period)) (by simp [p]) v 1#u64 h
      as ⟨out, hpath, hleaf⟩
    change ChildAt names p v (.Ok (some out))
    simp [ChildAt, decodeView, Optimized.ContextGrammar.View.child,
      Optimized.ContextGrammar.Window.child, hz, hpath, hleaf, p]

theorem in_scope_spec (names : Symbols) (p : Optimized.ContextGrammar.Period)
    (v : context_grammar.View) (scope : Usize) :
    context_grammar.in_scope v scope ⦃ out =>
      decodeView names p out = (decodeView names p v).rename (fun v : Optimized.TermView.ScopedVar => ⟨scope.val, v.slot⟩) ⦄ := by
  cases v with
  | mk path leaf =>
    cases leaf <;>
      simp [context_grammar.in_scope, decodeView, decodeLeaf,
        Optimized.ContextGrammar.View.rename, Optimized.ContextGrammar.Leaf.rename]

theorem conversion_charge_spec (names : Symbols) (p : Optimized.ContextGrammar.Period)
    (v : context_grammar.View) (limit : U64) :
    context_grammar.conversion_charge v limit ⦃ out =>
      out.map (fun charge => charge.val) =
        if (decodeView names p v).conversionCharge ≤ limit.val then
          some (decodeView names p v).conversionCharge else none ⦄ := by
  unfold context_grammar.conversion_charge
  split
  · rename_i h
    have hv : limit.val = 0 := by scalar_tac
    simp [Optimized.ContextGrammar.View.conversionCharge, decodeView, decodeWindow, hv]
  · rename_i h
    have hn : (1#u64).val ≤ limit.val := by scalar_tac
    step with U64.sub_spec hn as ⟨remaining, hremain, _⟩
    step with U64.div_spec remaining (y := 2#u64) (by decide) as ⟨nodes, hnodes⟩
    split
    · rename_i hgt
      have hlarge : ¬ 2 * v.path.length.val + 1 ≤ limit.val := by scalar_tac
      simp [Optimized.ContextGrammar.View.conversionCharge, decodeView, decodeWindow, hlarge]
    · rename_i hle
      have hb : 2 * v.path.length.val + 1 ≤ limit.val := by scalar_tac
      step with U64.mul_spec (show (2#u64).val * v.path.length.val ≤ U64.max by scalar_tac)
        as ⟨constructors, hctor⟩
      step with U64.add_spec (show constructors.val + (1#u64).val ≤ U64.max by scalar_tac)
        as ⟨charge, hcharge⟩
      simp [Optimized.ContextGrammar.View.conversionCharge, decodeView, decodeWindow, hb, hcharge, hctor]

private theorem empty_spec (p : Slice U32) (h : p.val.length = 0) :
    core.slice.Slice.is_empty p ⦃ b => b = true ⦄ := by
  refine WP.spec_mono (core.slice.Slice.is_empty_spec p) ?_
  intro b hb
  simpa [Slice.length, h] using hb

theorem lower_empty_spec (p : Slice U32) (h : p.val.length = 0)
    (rows : Slice context_grammar.Rule) (limit : Usize) :
    context_grammar.lower p rows limit ⦃ out => out = .Err .EmptyPeriod ⦄ := by
  unfold context_grammar.lower
  step with empty_spec p h as ⟨empty, he⟩
  simp [he]

theorem same_empty_spec (p q : Slice U32) (h : p.val.length = 0 ∨ q.val.length = 0)
    (left right : context_grammar.View) (limit : U64) :
    context_grammar.same p left q right limit ⦃ out =>
      out = .EmptyPeriod ⦄ := by
  unfold context_grammar.same
  by_cases he : p.val.length = 0
  · step with empty_spec p he as ⟨empty, hb⟩
    simp [hb]
  · step with nonempty_spec p (Nat.pos_of_ne_zero he) as ⟨empty, hb⟩
    simp only [hb, Bool.false_eq_true, ite_false]
    step with empty_spec q (h.resolve_left he) as ⟨empty', hb'⟩
    simp [hb']

theorem prefix_residual_empty_spec (p q : Slice U32)
    (h : p.val.length = 0 ∨ q.val.length = 0)
    (front : context_grammar.Window) (target : context_grammar.View) (limit : U64) :
    context_grammar.prefix_residual p front q target limit ⦃ out =>
      out = .EmptyPeriod ⦄ := by
  unfold context_grammar.prefix_residual
  by_cases he : p.val.length = 0
  · step with empty_spec p he as ⟨empty, hb⟩
    simp [hb]
  · step with nonempty_spec p (Nat.pos_of_ne_zero he) as ⟨empty, hb⟩
    simp only [hb, Bool.false_eq_true, ite_false]
    step with empty_spec q (h.resolve_left he) as ⟨empty', hb'⟩
    simp [hb']

end RwLogVerified.ContextGrammar
