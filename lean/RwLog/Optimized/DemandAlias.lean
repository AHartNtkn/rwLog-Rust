import RwLog.Optimized.Productivity

/-!
An alias path is ordered source evidence. Its last edge either returns
to a recorded row or reaches a body classified as zero.
-/

namespace RwLog.Optimized.DemandAlias

inductive Body where
  | zero
  | alias (target : Name)
  | outside
  deriving DecidableEq, Repr

def classify : Rel → Body
  | .zero | .or .zero .zero => .zero
  | .call target | .or .zero (.call target) | .or (.call target) .zero => .alias target
  | _ => .outside

theorem zero_possible (flags : Name → Bool) {body : Rel} (h : classify body = .zero) :
    Productivity.possible flags body = false := by
  cases body <;> simp [classify, Productivity.possible] at h ⊢
  case or lhs rhs => cases lhs <;> cases rhs <;> simp_all [Productivity.possible]

theorem alias_possible (flags : Name → Bool) {body : Rel} {target : Name}
    (h : classify body = .alias target) : Productivity.possible flags body = flags target := by
  cases body <;> simp [classify, Productivity.possible] at h ⊢
  case call key => exact congrArg flags h
  case or lhs rhs => cases lhs <;> cases rhs <;> simp_all [Productivity.possible]

variable {Key : Type}

inductive Path (P : Program) (names : Key → Name) (start : Key) : List Key → Key → Prop
  | initial : Path P names start [] start
  | advance {visited current next}
      (path : Path P names start visited current)
      (body : classify (P.body (names current)) = .alias (names next)) :
      Path P names start (visited ++ [current]) next

theorem Path.start_at {P : Program} {names : Key → Name} {start current : Key}
    {visited : List Key} (h : Path P names start visited current) :
    start ∈ visited ∨ start = current := by
  induction h with
  | initial => exact Or.inr rfl
  | advance _ _ ih =>
    rcases ih with h | rfl
    · exact Or.inl (List.mem_append_left _ h)
    · exact Or.inl (by simp)

theorem Path.successor_at {P : Program} {names : Key → Name} {start current : Key}
    {visited : List Key} (h : Path P names start visited current) :
    ∀ key ∈ visited, ∃ next, classify (P.body (names key)) = .alias (names next) ∧
      (next ∈ visited ∨ next = current) := by
  induction h with
  | initial => simp
  | @advance visited key next _ hbody ih =>
    intro i hi
    rcases List.mem_append.mp hi with hin | hin
    · obtain ⟨j, hj, hj' | rfl⟩ := ih i hin
      · exact ⟨j, hj, Or.inl (List.mem_append_left _ hj')⟩
      · exact ⟨_, hj, Or.inl (by simp)⟩
    · have he : i = key := by simpa using hin
      subst i
      exact ⟨next, hbody, Or.inr rfl⟩

private theorem closed_empty (P : Program) (names : Key → Name)
    (visited : List Key) (start : Key) (hstart : start ∈ visited)
    (hclosed : ∀ key ∈ visited, classify (P.body (names key)) = .zero ∨
      ∃ next ∈ visited, classify (P.body (names key)) = .alias (names next)) :
    P.pairs (.call (names start)) = ∅ := by
  let flags : Name → Bool := fun name => decide (name ∉ visited.map names)
  have hfalse (key : Key) (hkey : key ∈ visited) : flags (names key) = false := by
    exact decide_eq_false (fun hn => hn (List.mem_map_of_mem hkey))
  have hupper : Productivity.Upper P flags := by
    intro name hpossible
    by_cases hm : name ∈ visited.map names
    · obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hm
      rcases hclosed key hkey with hzero | ⟨next, hnext, halias⟩
      · rw [zero_possible flags hzero] at hpossible
        contradiction
      · rw [alias_possible flags halias, hfalse next hnext] at hpossible
        contradiction
    · exact decide_eq_true hm
  exact Productivity.empty_of_upper hupper (hfalse start hstart)

theorem Path.cycle_empty {P : Program} {names : Key → Name} {start current : Key}
    {visited : List Key} (h : Path P names start visited current) (hreentry : current ∈ visited) :
    P.pairs (.call (names start)) = ∅ := by
  apply closed_empty P names visited start
  · exact h.start_at.elim id (fun he => he.symm ▸ hreentry)
  · intro key hk
    obtain ⟨next, hnext, hin | rfl⟩ := h.successor_at key hk
    · exact Or.inr ⟨next, hin, hnext⟩
    · exact Or.inr ⟨_, hreentry, hnext⟩

theorem Path.zero_empty {P : Program} {names : Key → Name} {start current : Key}
    {visited : List Key} (h : Path P names start visited current)
    (hzero : classify (P.body (names current)) = .zero) :
    P.pairs (.call (names start)) = ∅ := by
  apply closed_empty P names (visited ++ [current]) start
  · rcases h.start_at with hstart | rfl
    · exact List.mem_append_left _ hstart
    · simp
  · intro key hk
    rcases List.mem_append.mp hk with hin | hfinal
    · obtain ⟨next, hnext, hin | rfl⟩ := h.successor_at key hin
      · exact Or.inr ⟨next, List.mem_append_left _ hin, hnext⟩
      · exact Or.inr ⟨_, by simp, hnext⟩
    · have he : key = current := by simpa using hfinal
      exact Or.inl (he.symm ▸ hzero)

end RwLog.Optimized.DemandAlias
