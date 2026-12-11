import RwLog.Optimized.TermView

/-!
# Periodic unary straight-line contexts

Each rule has one hole. A literal rule spells a finite path, and a join
composes two earlier contexts. The executable checker recognizes paths
that occupy consecutive windows of a shared explicit period. It retains
one phase and length per rule. Expanded paths occur in the specification
and when an explicitly budgeted source conversion is requested.
-/

namespace RwLog.Optimized.ContextGrammar

open TermView (ScopedVar ScopedTerm)

variable {α V : Type}

structure Period where
  symbols : Array Sym
  nonempty : 0 < symbols.size

def Period.ofSymbols (symbols : Array Sym) : Option Period :=
  if h : 0 < symbols.size then some ⟨symbols, h⟩ else none

theorem Period.ofSymbols_spec (symbols : Array Sym) (p : Period) :
    Period.ofSymbols symbols = some p ↔ p.symbols = symbols := by
  cases p with
  | mk entries positive =>
    simp only [Period.ofSymbols]
    split
    · simp [eq_comm]
    · rename_i hn
      constructor
      · simp
      · rintro rfl
        exact False.elim (hn positive)

def Period.width (p : Period) : Nat := p.symbols.size

def Period.phase (p : Period) (rank : Nat) : Nat := rank % p.width

def Period.read (p : Period) (rank : Nat) : Sym :=
  p.symbols[p.phase rank]'(Nat.mod_lt _ p.nonempty)

@[simp] private theorem read_phase_add (p : Period) (a b : Nat) :
    p.read (p.phase a + b) = p.read (a + b) := by
  simp only [Period.read, Period.phase, Nat.mod_add_mod]

private theorem read_mod (p : Period) (a i common : Nat) (h : p.width ∣ common) :
    p.read (a + i % common) = p.read (a + i) := by
  have hm : (a + i % common) % p.width = (a + i) % p.width := by
    rw [Nat.add_mod a, Nat.mod_mod_of_dvd i h, ← Nat.add_mod]
  simp only [Period.read, Period.phase, hm]

structure Window where
  phase : Nat
  length : Nat
  deriving DecidableEq, Repr

def Window.spell (p : Period) (w : Window) : List Sym :=
  List.ofFn fun i : Fin w.length => p.read (w.phase + i.val)

@[simp] theorem Window.spell_length (p : Period) (w : Window) :
    (w.spell p).length = w.length := List.length_ofFn

@[simp] theorem Window.spell_get (p : Period) (w : Window)
    (i : Nat) (h : i < (w.spell p).length) :
    (w.spell p)[i] = p.read (w.phase + i) := List.getElem_ofFn h

def Window.atRank (p : Period) (w : Window) (i : Nat) : Option Sym :=
  if i < w.length then some (p.read (w.phase + i)) else none

/-- A rank read uses one indexed access inside a window and zero outside it. -/
def Window.rankReads (w : Window) (i : Nat) : Nat :=
  if i < w.length then 1 else 0

theorem Window.rankReads_le (w : Window) (i : Nat) : w.rankReads i ≤ 1 := by
  unfold rankReads
  split <;> omega

theorem Window.rankReads_eq_one (p : Period) (w : Window) (i : Nat) :
    w.rankReads i = 1 ↔ (w.atRank p i).isSome = true := by
  by_cases h : i < w.length <;> simp [Window.rankReads, Window.atRank, h]

theorem Window.atRank_spec (p : Period) (w : Window) (i : Nat) :
    w.atRank p i = (w.spell p)[i]? := by
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem (by simpa)]
    simp [atRank, h]
  · rw [List.getElem?_eq_none (by simpa using (Nat.le_of_not_gt h))]
    simp [atRank, h]

def Window.root (p : Period) (w : Window) : Option Sym := w.atRank p 0

def Window.drop (p : Period) (w : Window) (n : Nat) : Window :=
  ⟨p.phase (w.phase + n), w.length - n⟩

def Window.child (p : Period) (w : Window) : Option Window :=
  if w.length = 0 then none else some (w.drop p 1)

theorem Window.drop_spec (p : Period) (w : Window) (n : Nat) :
    (w.drop p n).spell p = (w.spell p).drop n := by
  apply List.ext_getElem
  · simp [Window.drop]
  · intro i hi hj
    simp only [Window.spell_get, Window.drop, read_phase_add, List.getElem_drop]
    rw [Nat.add_assoc]

theorem Window.root_child (p : Period) (w : Window) (f : Sym) (c : Window)
    (hr : w.root p = some f) (hc : w.child p = some c) :
    w.spell p = f :: c.spell p := by
  have hp : 0 < w.length := by
    by_contra! hn
    have hz : w.length = 0 := by omega
    simp [Window.child, hz] at hc
  simp [Window.child, Nat.ne_of_gt hp] at hc
  subst c
  rw [Window.drop_spec]
  rw [Window.root, Window.atRank_spec] at hr
  cases hs : w.spell p with
  | nil => simp [hs] at hr
  | cons head tail =>
    simp [hs] at hr
    simp [hr]

/-- At most the product of the two explicit period widths is inspected. -/
def comparisonCount (p q : Period) (length : Nat) : Nat :=
  min length (p.width * q.width)

theorem comparisonCount_le (p q : Period) (length : Nat) :
    comparisonCount p q length ≤ p.width * q.width := min_le_right _ _

def comparisonRanks (p q : Period) (length : Nat) : List Nat :=
  List.range (comparisonCount p q length)

@[simp] theorem comparisonRanks_length (p q : Period) (length : Nat) :
    (comparisonRanks p q length).length = comparisonCount p q length := by
  simp [comparisonRanks]

def Window.same (p q : Period) (w z : Window) : Bool :=
  w.length == z.length &&
    (comparisonRanks p q w.length).all
      (fun i => p.read (w.phase + i) == q.read (z.phase + i))

theorem Window.same_iff (p q : Period) (w z : Window) :
    w.same p q z = true ↔ w.spell p = z.spell q := by
  simp only [Window.same, comparisonRanks, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hl, hm⟩
    apply List.ext_getElem (by simpa using hl)
    intro i hi hj
    simp only [Window.spell_get]
    let common := p.width * q.width
    by_cases h : i < common
    · exact hm i (lt_min (by simpa using hi) h)
    · have hp : p.width ∣ common := Nat.dvd_mul_right _ _
      have hq : q.width ∣ common := Nat.dvd_mul_left _ _
      have hmod : i % common < common := Nat.mod_lt i (Nat.mul_pos p.nonempty q.nonempty)
      have hs : i % common < comparisonCount p q w.length := by
        apply lt_min
        · exact lt_trans (lt_of_lt_of_le hmod (Nat.le_of_not_gt h)) (by simpa using hi)
        · exact hmod
      simpa only [read_mod _ _ _ _ hp, read_mod _ _ _ _ hq] using hm (i % common) hs
  · intro h
    refine ⟨by simpa using congrArg List.length h, ?_⟩
    intro i hi
    have hw : i < (w.spell p).length := by
      simpa using lt_of_lt_of_le hi (min_le_left _ _)
    have hz : i < (z.spell q).length := h ▸ hw
    have hs : (w.spell p)[i] = (z.spell q)[i] := by
      simpa only [List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hz,
        Option.some.injEq] using congrArg (fun l : List Sym => l[i]?) h
    simpa only [Window.spell_get] using hs

def Window.prefixResidual (p q : Period) (front target : Window) : Option Window :=
  if front.length ≤ target.length &&
      front.same p q { target with length := front.length } then
    some (target.drop q front.length)
  else none

/-- Concatenation is accepted when the second nonempty segment starts at
    the phase immediately after the first. -/
def Window.join (p : Period) (left right : Window) : Option Window :=
  if left.length = 0 then some right
  else if right.length = 0 then some left
  else if p.phase (left.phase + left.length) = p.phase right.phase then
    some ⟨left.phase, left.length + right.length⟩
  else none

private theorem Window.join_spec (p : Period) (left right result : Window)
    (h : left.join p right = some result) :
    result.spell p = left.spell p ++ right.spell p := by
  unfold Window.join at h
  split at h
  · have hnil : left.spell p = [] := List.length_eq_zero_iff.mp (by simpa)
    simpa [hnil] using congrArg (Window.spell p) (Option.some.inj h).symm
  · split at h
    · have hnil : right.spell p = [] := List.length_eq_zero_iff.mp (by simpa)
      simpa [hnil] using congrArg (Window.spell p) (Option.some.inj h).symm
    · split at h
      next hphase =>
        cases h
        apply List.ext_getElem (by simp)
        intro i hi hj
        by_cases hp : i < left.length
        · rw [List.getElem_append_left (by simpa)]
          simp
        · have hle : (left.spell p).length ≤ i := by simpa using Nat.le_of_not_gt hp
          rw [List.getElem_append_right hle]
          simp only [Window.spell_get, Window.spell_length]
          rw [← read_phase_add p right.phase, ← hphase, read_phase_add]
          congr 1
          omega
      next => contradiction

inductive Rule where
  | hole
  | literal (phase : Nat) (symbols : List Sym)
  | join (left right : Nat)
  deriving Repr

/-- Evaluate one grammar row in the source context language. -/
def Rule.expand (row : Rule) (earlier : Array (List Sym)) : Option (List Sym) :=
  match row with
  | .hole => some []
  | .literal _ symbols => some symbols
  | .join left right => do
    let l ← earlier[left]?
    let r ← earlier[right]?
    pure (l ++ r)

/-- Check and lower a grammar row using only earlier compact descriptors. -/
def Rule.lower (p : Period) (row : Rule) (earlier : Array Window) : Option Window :=
  match row with
  | .hole => some ⟨0, 0⟩
  | .literal phase symbols =>
    let w : Window := ⟨p.phase phase, symbols.length⟩
    if w.spell p = symbols then some w else none
  | .join left right => do
    let l ← earlier[left]?
    let r ← earlier[right]?
    l.join p r

private theorem Rule.lower_spec (p : Period) (row : Rule) (earlier : Array Window)
    (w : Window) (h : row.lower p earlier = some w) :
    row.expand (earlier.map (Window.spell p)) = some (w.spell p) := by
  cases row with
  | hole => simpa [Rule.lower, Rule.expand, Window.spell] using
      congrArg (Window.spell p) (Option.some.inj h)
  | literal phase symbols =>
    simp only [Rule.lower] at h
    split at h
    next hs =>
      cases h
      simp [Rule.expand, hs]
    next => contradiction
  | join left right =>
    simp only [Rule.lower] at h
    cases hl : earlier[left]? with
    | none => simp [hl] at h
    | some l =>
      cases hr : earlier[right]? with
      | none => simp [hl, hr] at h
      | some r =>
        simp [hl, hr] at h
        simp [Rule.expand, Array.getElem?_map, hl, hr, Window.join_spec _ _ _ _ h]

private def runRows (step : Rule → Array α → Option α) :
    List Rule → Array α → Option (Array α)
  | [], earlier => some earlier
  | row :: rows, earlier => do
    let item ← step row earlier
    runRows step rows (earlier.push item)

/-- The result table uses the original rule indices, with one record per row. -/
def lower (p : Period) (rows : List Rule) : Option (Array Window) :=
  runRows (Rule.lower p) rows #[]

def expand (rows : List Rule) : Option (Array (List Sym)) :=
  runRows Rule.expand rows #[]

private theorem runRows_size (step : Rule → Array α → Option α)
    (rows : List Rule) (earlier final : Array α)
    (h : runRows step rows earlier = some final) :
    final.size = earlier.size + rows.length := by
  induction rows generalizing earlier with
  | nil => simpa [runRows] using congrArg Array.size (Option.some.inj h).symm
  | cons row rows ih =>
    simp only [runRows] at h
    cases hs : step row earlier with
    | none => simp [hs] at h
    | some item =>
      simp [hs] at h
      simpa [Nat.add_assoc, Nat.add_comm 1] using ih (earlier.push item) h

theorem lower_records (p : Period) (rows : List Rule) (result : Array Window)
    (h : lower p rows = some result) : result.size = rows.length := by
  simpa [lower] using runRows_size (Rule.lower p) rows #[] result h

private theorem runRows_lower_spec (p : Period) (rows : List Rule)
    (earlier final : Array Window)
    (h : runRows (Rule.lower p) rows earlier = some final) :
    runRows Rule.expand rows (earlier.map (Window.spell p)) =
      some (final.map (Window.spell p)) := by
  induction rows generalizing earlier with
  | nil => simp [runRows] at h ⊢; rw [h]
  | cons row rows ih =>
    simp only [runRows] at h ⊢
    cases hs : row.lower p earlier with
    | none => simp [hs] at h
    | some item =>
      simp [hs] at h
      rw [row.lower_spec p earlier item hs]
      simpa [Array.map_push] using ih (earlier.push item) h

theorem lower_spec (p : Period) (rows : List Rule) (result : Array Window)
    (h : lower p rows = some result) :
    expand rows = some (result.map (Window.spell p)) := by
  simpa [expand] using runRows_lower_spec p rows #[] result h

/-- Each new row uses its predecessor twice. The previous bodies remain shared. -/
def doublingRows (predecessor : Nat) : Nat → List Rule
  | 0 => []
  | n + 1 => .join predecessor predecessor :: doublingRows (predecessor + 1) n

@[simp] theorem doublingRows_length (i n : Nat) : (doublingRows i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [doublingRows, ih]

private def powerWindow (p : Period) (k : Nat) : Window :=
  ⟨0, p.width * 2 ^ k⟩

private theorem join_powerWindow (p : Period) (k : Nat) :
    (powerWindow p k).join p (powerWindow p k) = some (powerWindow p (k + 1)) := by
  have hp : p.width * 2 ^ k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos p.nonempty (Nat.pow_pos (by decide)))
  simp [Window.join, powerWindow, hp, Period.phase, Nat.pow_succ, Nat.mul_two, Nat.mul_add]

private theorem runRows_doublings (p : Period) (i k n : Nat) (earlier : Array Window)
    (hsize : earlier.size = i + 1) (hrow : earlier[i]? = some (powerWindow p k)) :
    ∃ result, runRows (Rule.lower p) (doublingRows i n) earlier = some result ∧
      result[i + n]? = some (powerWindow p (k + n)) := by
  induction n generalizing earlier i k with
  | zero => exact ⟨earlier, rfl, hrow⟩
  | succ n ih =>
    let next := powerWindow p (k + 1)
    have hs : (Rule.join i i).lower p earlier = some next := by
      simpa [Rule.lower, hrow, next] using join_powerWindow p k
    have hn : (earlier.push next)[i + 1]? = some (powerWindow p (k + 1)) := by
      rw [Array.getElem?_push, hsize]
      simp [next]
    obtain ⟨out, hout, hlast⟩ := ih (i + 1) (k + 1) (earlier.push next)
      (by simp [hsize]) hn
    refine ⟨out, ?_, ?_⟩
    · simp [doublingRows, runRows, hs, hout]
    · simpa only [Nat.add_assoc, Nat.add_comm 1] using hlast

def powerRows (p : Period) (k : Nat) : List Rule :=
  .literal 0 p.symbols.toList :: doublingRows 0 k

/-- Recognizing a literal reads each of its symbols from the shared period.
    Other rule types read descriptors and manipulate their phases and lengths. -/
def recognitionReads : List Rule → Nat
  | [] => 0
  | .literal _ path :: rest => path.length + recognitionReads rest
  | .hole :: rest | .join _ _ :: rest => recognitionReads rest

theorem recognitionReads_powerRows (p : Period) (k : Nat) :
    recognitionReads (powerRows p k) = p.width := by
  have hz (i : Nat) : recognitionReads (doublingRows i k) = 0 := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => exact ih (i + 1)
  simp [powerRows, recognitionReads, Period.width, hz]

theorem lower_powerRows (p : Period) (k : Nat) :
    ∃ output, lower p (powerRows p k) = some output ∧
      output.size = k + 1 ∧ output[k]? = some ⟨0, p.width * 2 ^ k⟩ := by
  have hs : (powerWindow p 0).spell p = p.symbols.toList := by
    apply List.ext_getElem
    · simp [powerWindow, Period.width]
    · intro i hi hj
      have hp : i < p.width := by simpa [Period.width] using hj
      simp [powerWindow, Period.read, Period.phase, Nat.mod_eq_of_lt hp]
  obtain ⟨output, hr, hlook⟩ := runRows_doublings p 0 0 k #[powerWindow p 0] rfl rfl
  have hroot : (Rule.literal 0 p.symbols.toList).lower p #[] = some (powerWindow p 0) := by
    have hh : (⟨0, p.symbols.size⟩ : Window).spell p = p.symbols.toList := by
      simpa [powerWindow, Period.width] using hs
    simp [Rule.lower, Period.phase, powerWindow, Period.width, hh]
  have h : lower p (powerRows p k) = some output := by
    simp [lower, powerRows, runRows, hroot, hr]
  exact ⟨output, h, by simpa [powerRows] using lower_records p _ _ h,
    by simpa [powerWindow] using hlook⟩

private theorem Window.take_spec (p : Period) (w : Window) (k : Nat) (hk : k ≤ w.length) :
    ({ w with length := k } : Window).spell p = (w.spell p).take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i _ _
    simp [List.getElem_take]

theorem Window.prefixResidual_iff (p q : Period) (front target residual : Window) :
    front.prefixResidual p q target = some residual ↔
      front.spell p = (target.spell q).take front.length ∧
      front.length ≤ target.length ∧ residual = target.drop q front.length := by
  unfold Window.prefixResidual
  by_cases h : front.length ≤ target.length
  · have hm := Window.same_iff p q front { target with length := front.length }
    rw [Window.take_spec q target front.length h] at hm
    by_cases hs : front.spell p = (target.spell q).take front.length
    · have hb := hm.mpr hs
      simpa only [h, hs, hb, decide_true, Bool.true_and, ite_true, Option.some.injEq,
        true_and] using (eq_comm : target.drop q front.length = residual ↔
          residual = target.drop q front.length)
    · have hb : front.same p q { target with length := front.length } = false :=
        Bool.eq_false_iff.mpr (fun hsame => hs (hm.mp hsame))
      simp [h, hb, hs]
  · simp [h]

theorem Window.prefixResidual_spell (p q : Period) (front target residual : Window)
    (h : front.prefixResidual p q target = some residual) :
    target.spell q = front.spell p ++ residual.spell q := by
  obtain ⟨hf, _, rfl⟩ := (Window.prefixResidual_iff _ _ _ _ _).mp h
  rw [Window.drop_spec, hf, List.take_append_drop]

inductive Leaf where
  | atom (symbol : Sym)
  | variable (name : ScopedVar)
  deriving DecidableEq, Repr

def Leaf.denote : Leaf → ScopedTerm
  | .atom f => .sym f
  | .variable v => .var v

def Leaf.rename (ρ : ScopedVar → ScopedVar) : Leaf → Leaf
  | .atom symbol => .atom symbol
  | .variable name => .variable (ρ name)

@[simp] private theorem Leaf.denote_size (l : Leaf) : l.denote.size = 1 := by
  cases l <;> rfl

private theorem Leaf.denote_injective : Function.Injective Leaf.denote := by
  intro a b h
  cases a <;> cases b <;> simp_all [Leaf.denote]

/-- Unlike its expanded term, a view stores a shared explicit period, two
    natural numbers, and a leaf whose scope is part of its identity. -/
structure View where
  period : Period
  path : Window
  leaf : Leaf

def View.atRank (v : View) (rank : Nat) : Option (Sum Sym Leaf) :=
  if rank = v.path.length then some (.inr v.leaf)
  else (v.path.atRank v.period rank).map Sum.inl

def View.root (v : View) : Sum Sym Leaf :=
  match v.path.root v.period with
  | some f => .inl f
  | none => .inr v.leaf

def View.child (v : View) : Option View :=
  (v.path.child v.period).map fun child => { v with path := child }

def View.rename (v : View) (ρ : ScopedVar → ScopedVar) : View :=
  { v with leaf := v.leaf.rename ρ }

def View.same (v w : View) : Bool :=
  v.leaf == w.leaf && v.path.same v.period w.period w.path

/-- Interpret a path as a linear source context by inserting its tail once. -/
def plug (symbols : List Sym) (tail : Term V) : Term V :=
  symbols.foldr (fun f t => .app (.sym f) t) tail

theorem plug_append (left right : List Sym) (tail : Term V) :
    plug (left ++ right) tail = plug left (plug right tail) := by
  simp [plug, List.foldr_append]

@[simp] theorem plug_size (symbols : List Sym) (tail : Term V) :
    (plug symbols tail).size = tail.size + 2 * symbols.length := by
  induction symbols with
  | nil => simp [plug]
  | cons f symbols ih =>
    change (Term.app (.sym f) (plug symbols tail)).size = _
    simp only [Term.size, ih, List.length_cons]
    omega

private theorem plug_inj {left right : List Sym} {a b : Leaf}
    (h : plug left a.denote = plug right b.denote) :
    left = right ∧ a = b := by
  have hlen : left.length = right.length := by
    have hs := congrArg Term.size h
    simp only [plug_size, Leaf.denote_size] at hs
    omega
  induction left generalizing right with
  | nil =>
    have hr : right = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst right
    exact ⟨rfl, Leaf.denote_injective h⟩
  | cons l left ih =>
    cases right with
    | nil => simp at hlen
    | cons r right =>
      have hterm := Term.app.inj h
      have hf : l = r := Term.sym.inj hterm.1
      have ⟨hpath, hleaf⟩ := ih hterm.2 (by simpa using hlen)
      exact ⟨by simp [hf, hpath], hleaf⟩

def View.denote (v : View) : ScopedTerm :=
  plug (v.path.spell v.period) v.leaf.denote

theorem View.root_child (v child : View) (f : Sym) (hr : v.root = .inl f)
    (hc : v.child = some child) : v.denote = .app (.sym f) child.denote := by
  cases hp : v.path.root v.period with
  | none => simp [View.root, hp] at hr
  | some symbol =>
    simp [View.root, hp] at hr
    subst f
    cases hchild : v.path.child v.period with
    | none => simp [View.child, hchild] at hc
    | some path =>
      simp [View.child, hchild] at hc
      subst child
      simp [View.denote, Window.root_child _ _ _ _ hp hchild, plug]

theorem View.rank_spec (v : View) (rank : Nat) :
    v.atRank rank = ((v.path.spell v.period).map Sum.inl ++ [Sum.inr v.leaf])[rank]? := by
  unfold View.atRank
  rw [Window.atRank_spec]
  by_cases h : rank = v.path.length
  · simp [h]
  · by_cases hl : rank < v.path.length
    · simp [h, List.getElem?_append_left, hl]
    · have hk : v.path.length + 1 ≤ rank := by omega
      have hpath : (v.path.spell v.period).length ≤ rank := by
        simpa using Nat.le_of_not_gt hl
      have hread : ((v.path.spell v.period).map Sum.inl ++ [Sum.inr v.leaf]).length ≤ rank := by
        simpa using hk
      rw [List.getElem?_eq_none hpath, List.getElem?_eq_none hread]
      simp [h]

theorem View.same_iff (v w : View) : v.same w = true ↔ v.denote = w.denote := by
  simp only [View.same, Bool.and_eq_true, beq_iff_eq, Window.same_iff, View.denote]
  constructor
  · rintro ⟨hleaf, hpath⟩
    rw [hleaf, hpath]
  · intro h
    exact (plug_inj h).symm

theorem View.denote_rename (v : View) (ρ : ScopedVar → ScopedVar) :
    (v.rename ρ).denote = v.denote.bind (fun name => .var (ρ name)) := by
  unfold View.denote View.rename
  generalize v.path.spell v.period = symbols
  induction symbols with
  | nil => cases v.leaf <;> rfl
  | cons f symbols ih =>
    change Term.app (.sym f) (plug symbols (v.leaf.rename ρ).denote) =
      (Term.app (.sym f) (plug symbols v.leaf.denote)).bind (fun name => .var (ρ name))
    rw [Term.bind, ih]
    rfl

def View.conversionCharge (v : View) : Nat := 2 * v.path.length + 1

@[simp] theorem View.denote_size (v : View) : v.denote.size = v.conversionCharge := by
  simp [View.denote, View.conversionCharge, Nat.add_comm]

/-- Expansion is performed only if the caller budgets every source node. -/
def View.convert (v : View) (budget : Nat) : Option ScopedTerm :=
  if v.conversionCharge ≤ budget then some v.denote else none

theorem View.convert_iff (v : View) (budget : Nat) (term : ScopedTerm) :
    v.convert budget = some term ↔ term = v.denote ∧ term.size ≤ budget := by
  by_cases h : v.conversionCharge ≤ budget
  · simp only [View.convert, h, ite_true, Option.some.injEq]
    constructor
    · rintro rfl
      simpa using h
    · rintro ⟨he, _⟩
      exact he.symm
  · constructor
    · simp [View.convert, h]
    · rintro ⟨rfl, hs⟩
      exact False.elim (h (by simpa using hs))

theorem View.refuse_conversion (v : View) (budget : Nat) :
    v.convert budget = none ↔ budget < v.conversionCharge := by
  simp [View.convert]

/-- Attach an existing scoped leaf at the hole of the selected rule. -/
def recognize (p : Period) (rows : List Rule) (root : Nat) (leaf : Leaf) : Option View := do
  let output ← lower p rows
  let path ← output[root]?
  pure { period := p, path, leaf }

theorem recognize_spec (p : Period) (rows : List Rule) (root : Nat) (leaf : Leaf)
    (v : View) (h : recognize p rows root leaf = some v) :
    ∃ expanded symbols, expand rows = some expanded ∧ expanded[root]? = some symbols ∧
      v.leaf = leaf ∧ v.denote = plug symbols leaf.denote := by
  cases hl : lower p rows with
  | none => simp [recognize, hl] at h
  | some output =>
    cases hroot : output[root]? with
    | none => simp [recognize, hl, hroot] at h
    | some path =>
      simp [recognize, hl, hroot] at h
      subst v
      exact ⟨output.map (Window.spell p), path.spell p, lower_spec p rows output hl,
        by simp [Array.getElem?_map, hroot], rfl, rfl⟩

private def mixedPeriod : Period := ⟨#["f", "g"], by decide⟩

private def shiftedPeriod : Period := ⟨#["g", "f", "g", "f"], by decide⟩

private def mixedView (leaf : Leaf) : Option View :=
  recognize mixedPeriod (powerRows mixedPeriod 100) 100 leaf

#guard (Period.ofSymbols #[]).isNone
#guard (lower mixedPeriod (powerRows mixedPeriod 100)).map Array.size == some 101
#guard (mixedView (.atom "z")).map (·.path.length) == some (2 ^ 101)
#guard (mixedView (.atom "z")).map (·.root) == some (.inl "f")
#guard ((mixedView (.atom "z")).bind View.child).map (·.root) == some (.inl "g")
#guard (mixedView (.variable ⟨4, 2⟩)).bind (·.atRank (2 ^ 101)) ==
  some (.inr (.variable ⟨4, 2⟩))
#guard (do
  let a ← mixedView (.variable ⟨4, 2⟩)
  let b ← mixedView (.variable ⟨6, 2⟩)
  pure (a.same b, (a.rename fun v => { v with scope := 6 }).same b)) == some (false, true)
#guard ((mixedView (.atom "z")).bind (·.convert 100)).isNone
#guard (Window.same mixedPeriod shiftedPeriod ⟨0, 2 ^ 101⟩ ⟨1, 2 ^ 101⟩)
#guard !(Window.same mixedPeriod shiftedPeriod ⟨0, 2 ^ 101⟩ ⟨0, 2 ^ 101⟩)
#guard Window.prefixResidual mixedPeriod shiftedPeriod ⟨0, 2 ^ 100 + 1⟩ ⟨1, 2 ^ 101⟩ ==
  some ⟨2, 2 ^ 100 - 1⟩
#guard (lower mixedPeriod [.join 0 0]).isNone
#guard (lower mixedPeriod [.literal 0 ["f"], .join 0 0]).isNone

end RwLog.Optimized.ContextGrammar
