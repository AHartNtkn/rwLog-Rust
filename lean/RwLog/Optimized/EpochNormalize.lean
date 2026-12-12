import RwLog.SpanLayer.Derives
import RwLog.SpanLayer.Algebra

/-!
# The epoch-1 normalizer on the shared span kernel

The executable definitions and triple correctness proofs come from
`R000/Chain.lean`, `R000/Normalize.lean`, `R000/NormalizeCorrect.lean`,
`R000/Engine.lean`, and `R000/Correct.lean` at commit
`79098289dccd330bc81bae32ad5fc139009146f9`.
The span matching, composition, conjunction, and triple derivation modules
are shared with the current source.
-/

namespace RwLog.Optimized.EpochNormalize

section Chains

def idRel : Rel := .span Span.idSpan

/-- A chain of factors as an expression. -/
def toRel : List Rel → Rel
  | [] => idRel
  | [f] => f
  | f :: g :: fs => .seq f (toRel (g :: fs))

variable {P : Program}

theorem denote_idRel (ρ : Name → GRel) : denote ρ idRel = GRel.id := Span.den_idSpan

theorem denote_toRel_cons (ρ : Name → GRel) (f : Rel) (p : List Rel) :
    denote ρ (toRel (f :: p)) = (denote ρ f).comp (denote ρ (toRel p)) := by
  cases p with
  | nil => simp [toRel, denote_idRel, GRel.comp_id]
  | cons g p => rfl

theorem denote_toRel_append (ρ : Name → GRel) (p q : List Rel) :
    denote ρ (toRel (p ++ q)) = (denote ρ (toRel p)).comp (denote ρ (toRel q)) := by
  induction p with
  | nil => simp [toRel, denote_idRel, GRel.id_comp]
  | cons f p ih =>
    rw [List.cons_append, denote_toRel_cons, ih, denote_toRel_cons, GRel.comp_assoc]

theorem derivesN_idRel {n s} (h : DerivesN P n idRel s) : s = Span.idSpan := by
  cases h; rfl

theorem chain_cons_split {n f p s} (h : DerivesN P n (toRel (f :: p)) s) :
    ∃ s₁ s₂, DerivesN P n f s₁ ∧ DerivesN P n (toRel p) s₂ ∧
      s.den = (s₁.den).comp s₂.den := by
  cases p with
  | nil =>
    refine ⟨s, Span.idSpan, h, .span n _, ?_⟩
    rw [Span.den_idSpan, GRel.comp_id]
  | cons g p =>
    cases h with
    | seq h₁ h₂ hc => exact ⟨_, _, h₁, h₂, compose_some hc⟩

theorem chain_cons_join {n f p s₁ s₂} (h₁ : DerivesN P n f s₁) (h₂ : DerivesN P n (toRel p) s₂)
    (hne : ((s₁.den).comp s₂.den).Nonempty) :
    ∃ s, DerivesN P n (toRel (f :: p)) s ∧ (s₁.den).comp s₂.den = s.den := by
  cases p with
  | nil =>
    rw [derivesN_idRel h₂, Span.den_idSpan, GRel.comp_id]
    exact ⟨s₁, h₁, rfl⟩
  | cons g p =>
    obtain ⟨s, hc, hs⟩ := compose_isSome hne
    exact ⟨s, .seq h₁ h₂ hc, hs.symm⟩

theorem chain_split {n} : ∀ (p q : List Rel) {s}, DerivesN P n (toRel (p ++ q)) s →
    (s.den).Nonempty →
    ∃ s₁ s₂, DerivesN P n (toRel p) s₁ ∧ DerivesN P n (toRel q) s₂ ∧
      s.den = (s₁.den).comp s₂.den
  | [], q, s, h, _ => by
    refine ⟨Span.idSpan, s, .span n _, h, ?_⟩
    rw [Span.den_idSpan, GRel.id_comp]
  | f :: p, q, s, h, hne => by
    rw [List.cons_append] at h
    obtain ⟨sf, s', hf, h', hs⟩ := chain_cons_split h
    have hne' : (s'.den).Nonempty := GRel.comp_nonempty_right (hs ▸ hne)
    obtain ⟨sp, sq, hp, hq, hs'⟩ := chain_split p q h' hne'
    have hsub : s.den = ((sf.den).comp sp.den).comp sq.den := by
      rw [GRel.comp_assoc, hs, hs']
    obtain ⟨t, ht, ht'⟩ := chain_cons_join hf hp (GRel.comp_nonempty_left (hsub ▸ hne))
    exact ⟨t, sq, ht, hq, by rw [hsub, ht']⟩

theorem chain_join {n} : ∀ (p q : List Rel) {s₁ s₂}, DerivesN P n (toRel p) s₁ →
    DerivesN P n (toRel q) s₂ → ((s₁.den).comp s₂.den).Nonempty →
    ∃ s, DerivesN P n (toRel (p ++ q)) s ∧ (s₁.den).comp s₂.den = s.den
  | [], q, s₁, s₂, h₁, h₂, _ => by
    rw [derivesN_idRel h₁, Span.den_idSpan, GRel.id_comp]
    exact ⟨s₂, h₂, rfl⟩
  | f :: p, q, s₁, s₂, h₁, h₂, hne => by
    obtain ⟨sf, sp, hf, hp, hs⟩ := chain_cons_split h₁
    have hsub : (s₁.den).comp s₂.den = (sf.den).comp ((sp.den).comp s₂.den) := by
      rw [hs, GRel.comp_assoc]
    have hne' := hsub ▸ hne
    obtain ⟨t, ht, ht'⟩ := chain_join p q hp h₂ (GRel.comp_nonempty_right hne')
    have hne'' : ((sf.den).comp t.den).Nonempty := ht' ▸ hne'
    obtain ⟨u, hu, hu'⟩ := chain_cons_join hf ht hne''
    rw [List.cons_append]
    exact ⟨u, hu, by rw [hsub, ht', hu']⟩

end Chains

section Normalize

variable (P : Program)

/-- Replace every call by the body of its definition. -/
def unfold : Rel → Rel
  | .zero => .zero
  | .span s => .span s
  | .or a b => .or (unfold a) (unfold b)
  | .and a b => .and (unfold a) (unfold b)
  | .seq a b => .seq (unfold a) (unfold b)
  | .conv a => .conv (unfold a)
  | .call n => P.body n

/-- Unfold `k` times. -/
def unfoldN (k : Nat) (e : Rel) : Rel := (unfold P)^[k] e

/-- Join two chains, fusing the spans that meet at the boundary. `none`
means the fusion has no match, so the product is empty. -/
def joinSeq (p q : List Rel) : Option (List Rel) :=
  match p.getLast?, q with
  | some (.span a), .span b :: q' => (a.compose b).map fun c => p.dropLast ++ .span c :: q'
  | _, _ => some (p ++ q)

/-- Conjoin two products; two single spans are met directly. -/
def mkAnd (p q : List Rel) : Option (List Rel) :=
  match p, q with
  | [.span a], [.span b] => (a.meet b).map fun c => [.span c]
  | _, _ => some [.and (toRel p) (toRel q)]

/-- Normal form as a list of products. With `neg = true` it normalizes the
converse of the expression. -/
def norm : Bool → Rel → List (List Rel)
  | _, .zero => []
  | neg, .span s => [[.span (if neg then s.swap else s)]]
  | neg, .or a b => norm neg a ++ norm neg b
  | false, .seq a b => (norm false a).flatMap fun p => (norm false b).filterMap (joinSeq p)
  | true, .seq a b => (norm true b).flatMap fun p => (norm true a).filterMap (joinSeq p)
  | neg, .and a b => (norm neg a).flatMap fun p => (norm neg b).filterMap (mkAnd p)
  | neg, .conv a => norm (!neg) a
  | neg, .call n => [[if neg then .conv (.call n) else .call n]]

/-- The spans an expression derives without unfolding any call. -/
def derivs : Rel → List Span
  | .zero => []
  | .span s => [s]
  | .or a b => derivs a ++ derivs b
  | .seq a b => (derivs a).flatMap fun s₁ => (derivs b).filterMap s₁.compose
  | .and a b => (derivs a).flatMap fun s₁ => (derivs b).filterMap s₁.meet
  | .conv a => (derivs a).map Span.swap
  | .call _ => []

/-- `e` or its converse. -/
def orient (neg : Bool) (e : Rel) : Rel := if neg then .conv e else e

def orientS (neg : Bool) (s : Span) : Span := if neg then s.swap else s

end Normalize

section Correctness

variable {P : Program}

/-! ## Unfolding -/

theorem sem_unfold (e : Rel) : denote P.meaning (unfold P e) = denote P.meaning e := by
  induction e with
  | zero => rfl
  | span s => rfl
  | or a b iha ihb => simp [unfold, denote, iha, ihb]
  | and a b iha ihb => simp [unfold, denote, iha, ihb]
  | seq a b iha ihb => simp [unfold, denote, iha, ihb]
  | conv a iha => simp [unfold, denote, iha]
  | call n => simp [unfold, denote, P.meaning_eq n]

theorem sem_unfoldN (k : Nat) (e : Rel) : P.sem (unfoldN P k e) = P.sem e := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [unfoldN, Function.iterate_succ_apply]
    exact (ih _).trans (sem_unfold e)

theorem derivesN_unfold {k e s} (h : DerivesN P k e s) :
    ∀ {n}, k = n + 1 → DerivesN P n (unfold P e) s := by
  induction h with
  | span _ s => intro n _; exact .span n s
  | orl _ ih => intro n hk; exact .orl (ih hk)
  | orr _ ih => intro n hk; exact .orr (ih hk)
  | seq _ _ hc ih₁ ih₂ => intro n hk; exact .seq (ih₁ hk) (ih₂ hk) hc
  | and _ _ hc ih₁ ih₂ => intro n hk; exact .and (ih₁ hk) (ih₂ hk) hc
  | conv _ ih => intro n hk; exact .conv (ih hk)
  | call h _ => intro n hk; cases hk; exact h

theorem derivesN_unfoldN {e s} : ∀ (k n : Nat), DerivesN P (n + k) e s →
    DerivesN P n (unfoldN P k e) s
  | 0, n, h => h
  | k + 1, n, h => by
    rw [unfoldN, Function.iterate_succ_apply]
    exact derivesN_unfoldN k n (derivesN_unfold h (by omega))

/-! ## Derivations without unfolding -/

theorem mem_derivs {e s} : s ∈ derivs e ↔ DerivesN P 0 e s := by
  induction e generalizing s with
  | zero => simp [derivs]; intro h; cases h
  | span t =>
    simp only [derivs, List.mem_singleton]
    constructor
    · rintro rfl; exact .span 0 _
    · intro h; cases h; rfl
  | or a b iha ihb =>
    simp only [derivs, List.mem_append, iha, ihb]
    constructor
    · rintro (h | h)
      · exact .orl h
      · exact .orr h
    · intro h; cases h with
      | orl h => exact Or.inl h
      | orr h => exact Or.inr h
  | and a b iha ihb =>
    simp only [derivs, List.mem_flatMap, List.mem_filterMap, iha, ihb]
    constructor
    · rintro ⟨s₁, h₁, s₂, h₂, hc⟩; exact .and h₁ h₂ hc
    · intro h; cases h with
      | and h₁ h₂ hc => exact ⟨_, h₁, _, h₂, hc⟩
  | seq a b iha ihb =>
    simp only [derivs, List.mem_flatMap, List.mem_filterMap, iha, ihb]
    constructor
    · rintro ⟨s₁, h₁, s₂, h₂, hc⟩; exact .seq h₁ h₂ hc
    · intro h; cases h with
      | seq h₁ h₂ hc => exact ⟨_, h₁, _, h₂, hc⟩
  | conv a iha =>
    simp only [derivs, List.mem_map, iha]
    constructor
    · rintro ⟨t, h, rfl⟩; exact .conv h
    · intro h; cases h with
      | conv h => exact ⟨_, h, rfl⟩
  | call n => simp [derivs]; intro h; cases h

theorem derivesN_zero_of_callFree {n e s} (h : DerivesN P n e s) (hc : e.calls = []) :
    DerivesN P 0 e s := by
  induction h with
  | span _ s => exact .span 0 s
  | orl _ ih => simp [RelOf.calls] at hc; exact .orl (ih hc.1)
  | orr _ ih => simp [RelOf.calls] at hc; exact .orr (ih hc.2)
  | seq _ _ hcs ih₁ ih₂ => simp [RelOf.calls] at hc; exact .seq (ih₁ hc.1) (ih₂ hc.2) hcs
  | and _ _ hcs ih₁ ih₂ => simp [RelOf.calls] at hc; exact .and (ih₁ hc.1) (ih₂ hc.2) hcs
  | conv _ ih => simp [RelOf.calls] at hc; exact .conv (ih hc)
  | call _ _ => simp [RelOf.calls] at hc

/-! ## Joining chains -/

theorem denote_toRel_snoc (ρ : Name → GRel) (p : List Rel) (x : Rel) :
    denote ρ (toRel (p ++ [x])) = (denote ρ (toRel p)).comp (denote ρ x) := by
  rw [denote_toRel_append]; rfl

theorem joinSeq_sound (ρ : Name → GRel) {p q r : List Rel} (h : joinSeq p q = some r) :
    denote ρ (toRel r) ⊆ (denote ρ (toRel p)).comp (denote ρ (toRel q)) := by
  unfold joinSeq at h
  split at h
  · rename_i a b q' hl
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp : p = p.dropLast ++ [.span a] := (List.dropLast_append_getLast? _ hl).symm
    conv_rhs => rw [hp]
    rw [denote_toRel_snoc, denote_toRel_cons, denote_toRel_append, denote_toRel_cons]
    simp only [denote]
    rw [compose_some hc, GRel.comp_assoc (Span.den a), GRel.comp_assoc (denote ρ (toRel p.dropLast))]
  · cases h; rw [denote_toRel_append]

theorem derivesN_toRel_single {n x s} (h : DerivesN P n (toRel [x]) s) : DerivesN P n x s := h

theorem joinSeq_complete {n p q s₁ s₂} (h₁ : DerivesN P n (toRel p) s₁)
    (h₂ : DerivesN P n (toRel q) s₂) (hne : ((s₁.den).comp s₂.den).Nonempty) :
    ∃ r, joinSeq p q = some r ∧ ∃ s, DerivesN P n (toRel r) s ∧ (s₁.den).comp s₂.den ⊆ s.den := by
  unfold joinSeq
  split
  · rename_i a b q' hl
    have hp : p = p.dropLast ++ [.span a] := (List.dropLast_append_getLast? _ hl).symm
    rw [hp] at h₁
    obtain ⟨sp, sa, hsp, hsa, hs₁⟩ := chain_split _ _ h₁ (GRel.comp_nonempty_left hne)
    obtain ⟨sb, sq, hsb, hsq, hs₂⟩ := chain_cons_split h₂
    obtain rfl : sa = a := by cases hsa; rfl
    obtain rfl : sb = b := by cases hsb; rfl
    have hsub : (s₁.den).comp s₂.den ⊆ (sp.den).comp (((sa.den).comp sb.den).comp sq.den) := by
      calc (s₁.den).comp s₂.den
          ⊆ ((sp.den).comp sa.den).comp ((sb.den).comp sq.den) := GRel.comp_mono hs₁.le hs₂.le
        _ = (sp.den).comp (((sa.den).comp sb.den).comp sq.den) := by
          simp only [GRel.comp_assoc]
    have hne' := hne.mono hsub
    obtain ⟨c, hc, hcd⟩ := compose_isSome
      (GRel.comp_nonempty_left (GRel.comp_nonempty_right hne'))
    refine ⟨_, by rw [hc]; rfl, ?_⟩
    rw [← hcd] at hsub hne'
    obtain ⟨t, ht, ht'⟩ := chain_cons_join (.span n c) hsq (GRel.comp_nonempty_right hne')
    obtain ⟨u, hu, hu'⟩ := chain_join _ _ hsp ht (hne'.mono (GRel.comp_mono le_rfl ht'.le))
    exact ⟨u, hu, hsub.trans ((GRel.comp_mono le_rfl ht'.le).trans hu'.le)⟩
  · obtain ⟨s, hs, he⟩ := chain_join _ _ h₁ h₂ hne
    exact ⟨_, rfl, s, hs, he.le⟩

/-! ## Conjoining products -/

theorem mkAnd_sound (ρ : Name → GRel) {p q r : List Rel} (h : mkAnd p q = some r) :
    denote ρ (toRel r) ⊆ (denote ρ (toRel p)).meet (denote ρ (toRel q)) := by
  unfold mkAnd at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    show c.den ⊆ _
    rw [meet_some hc]; exact le_rfl
  · cases h; exact le_rfl

theorem mkAnd_complete {n p q s₁ s₂} (h₁ : DerivesN P n (toRel p) s₁)
    (h₂ : DerivesN P n (toRel q) s₂) (hne : ((s₁.den).meet s₂.den).Nonempty) :
    ∃ r, mkAnd p q = some r ∧ ∃ s, DerivesN P n (toRel r) s ∧ (s₁.den).meet s₂.den ⊆ s.den := by
  unfold mkAnd
  split
  · rename_i a b
    cases h₁; cases h₂
    obtain ⟨c, hc, hcd⟩ := meet_isSome hne
    exact ⟨_, by rw [hc]; rfl, c, .span n c, hcd.ge⟩
  · obtain ⟨s, hc, hs⟩ := meet_isSome hne
    exact ⟨_, rfl, s, .and h₁ h₂ hc, hs.ge⟩

/-! ## Normalization -/

theorem denote_orient (ρ : Name → GRel) (neg : Bool) (e : Rel) :
    denote ρ (orient neg e) = if neg then (denote ρ e).inv else denote ρ e := by
  cases neg <;> rfl

theorem norm_sound (ρ : Name → GRel) :
    ∀ (neg : Bool) (e : Rel), ∀ p ∈ norm neg e, denote ρ (toRel p) ⊆ denote ρ (orient neg e)
  | _, .zero, p, hp => by simp [norm] at hp
  | neg, .span s, p, hp => by
    simp only [norm, List.mem_singleton] at hp; subst hp
    cases neg
    · exact le_rfl
    · show s.swap.den ⊆ _; rw [swap_den]; exact le_rfl
  | neg, .or a b, p, hp => by
    simp only [norm, List.mem_append] at hp
    rw [denote_orient]
    rcases hp with hp | hp
    · have := norm_sound ρ neg a p hp; rw [denote_orient] at this
      cases neg
      · exact this.trans Set.subset_union_left
      · exact this.trans (GRel.inv_mono Set.subset_union_left)
    · have := norm_sound ρ neg b p hp; rw [denote_orient] at this
      cases neg
      · exact this.trans Set.subset_union_right
      · exact this.trans (GRel.inv_mono Set.subset_union_right)
  | false, .seq a b, p, hp => by
    simp only [norm, List.mem_flatMap, List.mem_filterMap] at hp
    obtain ⟨p₁, hp₁, p₂, hp₂, hj⟩ := hp
    exact (joinSeq_sound ρ hj).trans
      (GRel.comp_mono (norm_sound ρ false a p₁ hp₁) (norm_sound ρ false b p₂ hp₂))
  | true, .seq a b, p, hp => by
    simp only [norm, List.mem_flatMap, List.mem_filterMap] at hp
    obtain ⟨p₁, hp₁, p₂, hp₂, hj⟩ := hp
    refine (joinSeq_sound ρ hj).trans ?_
    show _ ⊆ (GRel.comp _ _).inv
    rw [GRel.inv_comp]
    exact GRel.comp_mono (norm_sound ρ true b p₁ hp₁) (norm_sound ρ true a p₂ hp₂)
  | neg, .and a b, p, hp => by
    simp only [norm, List.mem_flatMap, List.mem_filterMap] at hp
    obtain ⟨p₁, hp₁, p₂, hp₂, hj⟩ := hp
    refine (mkAnd_sound ρ hj).trans ?_
    have h₁ := norm_sound ρ neg a p₁ hp₁
    have h₂ := norm_sound ρ neg b p₂ hp₂
    rw [denote_orient] at h₁ h₂ ⊢
    cases neg
    · exact GRel.meet_mono h₁ h₂
    · show _ ⊆ (GRel.meet _ _).inv
      rw [GRel.inv_meet]; exact GRel.meet_mono h₁ h₂
  | neg, .conv a, p, hp => by
    simp only [norm] at hp
    have := norm_sound ρ (!neg) a p hp
    rw [denote_orient] at this ⊢
    cases neg
    · exact this
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at this ⊢
      show _ ⊆ (GRel.inv _).inv
      rw [GRel.inv_inv]; exact this
  | neg, .call n, p, hp => by
    simp only [norm, List.mem_singleton] at hp; subst hp
    cases neg <;> exact le_rfl

theorem orientS_den (neg : Bool) (s : Span) :
    (orientS neg s).den = if neg then (s.den).inv else s.den := by
  cases neg
  · rfl
  · exact swap_den s

theorem norm_complete {n e s} (h : DerivesN P n e s) :
    ∀ neg, ((orientS neg s).den).Nonempty →
      ∃ p ∈ norm neg e, ∃ s', DerivesN P n (toRel p) s' ∧ (orientS neg s).den ⊆ s'.den := by
  induction h with
  | span n s =>
    intro neg _
    cases neg
    · exact ⟨[.span s], by simp [norm], s, .span n s, le_rfl⟩
    · exact ⟨[.span s.swap], by simp [norm], s.swap, .span n _, le_rfl⟩
  | orl _ ih =>
    intro neg hne
    obtain ⟨p, hp, s', h', hs⟩ := ih neg hne
    exact ⟨p, by simp [norm, hp], s', h', hs⟩
  | orr _ ih =>
    intro neg hne
    obtain ⟨p, hp, s', h', hs⟩ := ih neg hne
    exact ⟨p, by simp [norm, hp], s', h', hs⟩
  | @seq n a b s₁ s₂ s _ _ hc ih₁ ih₂ =>
    intro neg hne
    rw [orientS_den, compose_some hc] at hne ⊢
    cases neg
    · simp only [Bool.false_eq_true, ite_false] at hne ⊢
      obtain ⟨p₁, hp₁, t₁, ht₁, hs₁⟩ := ih₁ false (by simpa [orientS] using GRel.comp_nonempty_left hne)
      obtain ⟨p₂, hp₂, t₂, ht₂, hs₂⟩ := ih₂ false (by simpa [orientS] using GRel.comp_nonempty_right hne)
      have hsub := GRel.comp_mono hs₁ hs₂
      obtain ⟨r, hr, u, hu, hu'⟩ := joinSeq_complete ht₁ ht₂ (hne.mono hsub)
      exact ⟨r, by simp only [norm, List.mem_flatMap, List.mem_filterMap]; exact ⟨p₁, hp₁, p₂, hp₂, hr⟩,
        u, hu, hsub.trans hu'⟩
    · simp only [ite_true] at hne ⊢
      rw [GRel.inv_comp] at hne ⊢
      obtain ⟨p₂, hp₂, t₂, ht₂, hs₂⟩ := ih₂ true (by rw [orientS_den]; exact GRel.comp_nonempty_left hne)
      obtain ⟨p₁, hp₁, t₁, ht₁, hs₁⟩ := ih₁ true (by rw [orientS_den]; exact GRel.comp_nonempty_right hne)
      rw [orientS_den] at hs₁ hs₂
      have hsub := GRel.comp_mono hs₂ hs₁
      obtain ⟨r, hr, u, hu, hu'⟩ := joinSeq_complete ht₂ ht₁ (hne.mono hsub)
      exact ⟨r, by simp only [norm, List.mem_flatMap, List.mem_filterMap]; exact ⟨p₂, hp₂, p₁, hp₁, hr⟩,
        u, hu, hsub.trans hu'⟩
  | @and n a b s₁ s₂ s _ _ hc ih₁ ih₂ =>
    intro neg hne
    have heq : (orientS neg s).den = ((orientS neg s₁).den).meet (orientS neg s₂).den := by
      rw [orientS_den, orientS_den, orientS_den, meet_some hc]
      cases neg
      · rfl
      · simp only [ite_true]; rw [GRel.inv_meet]
    rw [heq] at hne ⊢
    have hn1 : ((orientS neg s₁).den).Nonempty := by
      obtain ⟨x, A, B, ha, _, _⟩ := hne; exact ⟨_, ha⟩
    have hn2 : ((orientS neg s₂).den).Nonempty := by
      obtain ⟨x, A, B, _, hb, _⟩ := hne; exact ⟨_, hb⟩
    obtain ⟨p₁, hp₁, t₁, ht₁, hs₁⟩ := ih₁ neg hn1
    obtain ⟨p₂, hp₂, t₂, ht₂, hs₂⟩ := ih₂ neg hn2
    have hsub := GRel.meet_mono hs₁ hs₂
    obtain ⟨r, hr, u, hu, hu'⟩ := mkAnd_complete ht₁ ht₂ (hne.mono hsub)
    exact ⟨r, by simp only [norm, List.mem_flatMap, List.mem_filterMap]; exact ⟨p₁, hp₁, p₂, hp₂, hr⟩,
      u, hu, hsub.trans hu'⟩
  | @conv n a s _ ih =>
    intro neg hne
    have heq : orientS neg s.swap = orientS (!neg) s := by
      cases neg <;> rfl
    rw [heq] at hne ⊢
    obtain ⟨p, hp, s', h', hs⟩ := ih (!neg) hne
    exact ⟨p, by simpa [norm] using hp, s', h', hs⟩
  | @call n m s h _ =>
    intro neg _
    cases neg
    · exact ⟨[.call m], by simp [norm], s, .call h, le_rfl⟩
    · exact ⟨[.conv (.call m)], by simp [norm], s.swap, .conv (.call h), le_rfl⟩

end Correctness

section Rounds

variable (P : Program) (q : Rel)

/-- The products of round `k`. -/
def products (P : Program) (q : Rel) (k : Nat) : List (List Rel) :=
  norm false (unfoldN P k q)

/-- The spans emitted in round `k`. -/
def roundSpans (P : Program) (q : Rel) (k : Nat) : List Span :=
  (products P q k).flatMap fun p => derivs (toRel p)

/-- Round `k` is final when no product contains a call. -/
def roundFinal (P : Program) (q : Rel) (k : Nat) : Bool :=
  (products P q k).all fun p => (toRel p).calls.isEmpty

variable {P q}

theorem roundFinal_iff {k : Nat} :
    roundFinal P q k = true ↔ ∀ p ∈ products P q k, (toRel p).calls = [] := by
  simp [roundFinal, List.all_eq_true]

theorem roundSpans_sound {k : Nat} {a : Span} (h : a ∈ roundSpans P q k) : a.den ⊆ P.sem q := by
  simp only [roundSpans, List.mem_flatMap] at h
  obtain ⟨p, hp, ha⟩ := h
  have hd : Derives P (toRel p) a := (mem_derivs.1 ha).derives
  refine hd.den_subset.trans ?_
  have := norm_sound P.meaning false (unfoldN P k q) p hp
  rw [← sem_unfoldN k q]
  exact this

theorem roundSpans_cover {k n : Nat} {s : Span} (h : DerivesN P (n + k) q s)
    (hne : (s.den).Nonempty) (hk : n = 0 ∨ roundFinal P q k = true) :
    ∃ a ∈ roundSpans P q k, s.den ⊆ a.den := by
  have h' := derivesN_unfoldN k n h
  obtain ⟨p, hp, s', hs', hsub⟩ := norm_complete h' false hne
  have h0 : DerivesN P 0 (toRel p) s' := by
    rcases hk with rfl | hk
    · exact hs'
    · exact derivesN_zero_of_callFree hs' (roundFinal_iff.1 hk p hp)
  exact ⟨s', List.mem_flatMap.2 ⟨p, hp, mem_derivs.2 h0⟩, hsub⟩

end Rounds

section Fused

variable (P : Program)

private theorem unfoldN_succ (k : Nat) (q : Rel) :
    unfoldN P (k + 1) q = unfold P (unfoldN P k q) :=
  Function.iterate_succ_apply' _ _ _

@[simp] theorem unfoldN_zero (k : Nat) : unfoldN P k .zero = .zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldN_succ, ih, unfold]

@[simp] theorem unfoldN_span (k : Nat) (s : Span) :
    unfoldN P k (.span s) = .span s := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldN_succ, ih, unfold]

@[simp] theorem unfoldN_or (k : Nat) (a b : Rel) :
    unfoldN P k (.or a b) = .or (unfoldN P k a) (unfoldN P k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldN_succ, ih, unfold]

@[simp] theorem unfoldN_and (k : Nat) (a b : Rel) :
    unfoldN P k (.and a b) = .and (unfoldN P k a) (unfoldN P k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldN_succ, ih, unfold]

@[simp] theorem unfoldN_seq (k : Nat) (a b : Rel) :
    unfoldN P k (.seq a b) = .seq (unfoldN P k a) (unfoldN P k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldN_succ, ih, unfold]

@[simp] theorem unfoldN_conv (k : Nat) (a : Rel) :
    unfoldN P k (.conv a) = .conv (unfoldN P k a) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [unfoldN_succ, ih, unfold]

@[simp] theorem unfoldN_call (k : Nat) (n : Name) :
    unfoldN P (k + 1) (.call n) = unfoldN P k (P.body n) :=
  Function.iterate_succ_apply _ _ _

/-- Compute the pinned products without allocating the fully unfolded expression. -/
def normalize (depth : Nat) (neg : Bool) (q : Rel) : List (List Rel) :=
  match q with
  | .zero => []
  | .span s => [[.span (if neg then s.swap else s)]]
  | .or a b => normalize depth neg a ++ normalize depth neg b
  | .and a b => (normalize depth neg a).flatMap fun p => (normalize depth neg b).filterMap (mkAnd p)
  | .seq a b =>
    if neg then
      (normalize depth true b).flatMap fun p => (normalize depth true a).filterMap (joinSeq p)
    else
      (normalize depth false a).flatMap fun p => (normalize depth false b).filterMap (joinSeq p)
  | .conv a => normalize depth (!neg) a
  | .call n =>
    match depth with
    | 0 => [[if neg then .conv (.call n) else .call n]]
    | k + 1 => normalize k neg (P.body n)
termination_by (depth, sizeOf q)

theorem normalize_eq (depth : Nat) (neg : Bool) (q : Rel) :
    normalize P depth neg q = norm neg (unfoldN P depth q) := by
  cases q with
  | zero => simp [normalize, norm]
  | span s => simp [normalize, norm]
  | or a b =>
    simp only [normalize, unfoldN_or, norm, normalize_eq depth neg a, normalize_eq depth neg b]
  | and a b =>
    simp only [normalize, unfoldN_and, norm, normalize_eq depth neg a, normalize_eq depth neg b]
  | seq a b =>
    cases neg <;>
      simp only [normalize, unfoldN_seq, norm, Bool.false_eq_true, ite_false, ite_true,
        normalize_eq depth _ a, normalize_eq depth _ b]
  | conv a => simp only [normalize, unfoldN_conv, norm, normalize_eq depth (!neg) a]
  | call n =>
    cases depth with
    | zero => rw [normalize]; rfl
    | succ k => simp only [normalize, unfoldN_call, normalize_eq k neg (P.body n)]
termination_by (depth, sizeOf q)

theorem normalize_products (q : Rel) (k : Nat) :
    normalize P k false q = products P q k :=
  normalize_eq P k false q

end Fused

section ClosedProducts

private theorem toRel_calls (p : List Rel) : (toRel p).calls = p.flatMap RelOf.calls := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp [toRel]
    | cons b p =>
      change a.calls ++ (toRel (b :: p)).calls =
        a.calls ++ ((b :: p).flatMap RelOf.calls)
      rw [ih]

private theorem joinSeq_calls {p q r : List Rel} (h : joinSeq p q = some r) :
    (toRel r).calls = (toRel p).calls ++ (toRel q).calls := by
  unfold joinSeq at h
  split at h
  · rename_i a b q' hl
    obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.1 h
    have hp : p = p.dropLast ++ [.span a] := (List.dropLast_append_getLast? _ hl).symm
    simp only [toRel_calls]
    conv_rhs => rw [hp]
    simp [RelOf.calls]
  · cases h
    simp [toRel_calls]

private theorem mkAnd_calls {p q r : List Rel} (h : mkAnd p q = some r) :
    (toRel r).calls = (toRel p).calls ++ (toRel q).calls := by
  unfold mkAnd at h
  split at h
  · obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl
  · cases h
    rfl

/-- Rebracketing a product chain preserves its ordered call occurrences. -/
theorem chain_calls (p : List Rel) : (toRel p).calls = p.flatMap RelOf.calls := toRel_calls p

/-- A successful sequence fusion removes no call occurrence. -/
theorem joinSeq_preserves_calls {p q r : List Rel} (joined : joinSeq p q = some r) :
    (toRel r).calls = (toRel p).calls ++ (toRel q).calls := joinSeq_calls joined

/-- A ground witness survives a product join, with its store and the call occurrences of both factors. -/
theorem joinSeq_witness (ρ : Name → GRel) {p q : List Rel} {x : GTerm × GTerm × GStore}
    (witness : x ∈ (denote ρ (toRel p)).comp (denote ρ (toRel q))) :
    ∃ r, joinSeq p q = some r ∧ x ∈ denote ρ (toRel r) ∧
      (toRel r).calls = (toRel p).calls ++ (toRel q).calls := by
  unfold joinSeq
  split
  · rename_i a b tail last
    have shape : p = p.dropLast ++ [.span a] := (List.dropLast_append_getLast? _ last).symm
    have associated : x ∈ (denote ρ (toRel p.dropLast)).comp ((a.den.comp b.den).comp (denote ρ (toRel tail))) := by
      rw [show denote ρ (toRel p) = (denote ρ (toRel p.dropLast)).comp a.den by
        conv_lhs => rw [shape]
        exact denote_toRel_snoc ρ _ _, denote_toRel_cons] at witness
      simpa only [denote, GRel.comp_assoc] using witness
    have nonempty := GRel.comp_nonempty_left (GRel.comp_nonempty_right (show _ from ⟨x, associated⟩))
    obtain ⟨c, fused, den⟩ := compose_isSome nonempty
    refine ⟨p.dropLast ++ .span c :: tail, by simp [fused], ?_, joinSeq_calls ?_⟩
    · rw [denote_toRel_append, denote_toRel_cons]
      simpa only [denote, den] using associated
    · unfold joinSeq
      simp [last, fused]
  · refine ⟨_, rfl, ?_, ?_⟩
    · rwa [denote_toRel_append]
    · simp [toRel_calls]

/-- A ground witness survives a product meet, with its store and the call occurrences of both factors. -/
theorem mkAnd_witness (ρ : Name → GRel) {p q : List Rel} {x : GTerm × GTerm × GStore}
    (witness : x ∈ (denote ρ (toRel p)).meet (denote ρ (toRel q))) :
    ∃ r, mkAnd p q = some r ∧ x ∈ denote ρ (toRel r) ∧
      (toRel r).calls = (toRel p).calls ++ (toRel q).calls := by
  unfold mkAnd
  split
  · rename_i a b
    change x ∈ a.den.meet b.den at witness
    obtain ⟨c, fused, den⟩ := meet_isSome ⟨x, witness⟩
    refine ⟨[.span c], by simp [fused], ?_, rfl⟩
    change x ∈ c.den
    rwa [den]
  · exact ⟨[.and (toRel p) (toRel q)], rfl, witness, rfl⟩

private theorem eq_single_span_of_joinSeq {p q r : List Rel}
    (h : joinSeq p q = some r)
    (left : (toRel p).calls = [] → ∃ a, p = [.span a])
    (right : (toRel q).calls = [] → ∃ a, q = [.span a])
    (closed : (toRel r).calls = []) : ∃ a, r = [.span a] := by
  rw [joinSeq_calls h, List.append_eq_nil_iff] at closed
  obtain ⟨a, rfl⟩ := left closed.1
  obtain ⟨b, rfl⟩ := right closed.2
  change (a.compose b).map (fun c => [.span c]) = some r at h
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c, rfl⟩

private theorem eq_single_span_of_mkAnd {p q r : List Rel}
    (h : mkAnd p q = some r)
    (left : (toRel p).calls = [] → ∃ a, p = [.span a])
    (right : (toRel q).calls = [] → ∃ a, q = [.span a])
    (closed : (toRel r).calls = []) : ∃ a, r = [.span a] := by
  rw [mkAnd_calls h, List.append_eq_nil_iff] at closed
  obtain ⟨a, rfl⟩ := left closed.1
  obtain ⟨b, rfl⟩ := right closed.2
  change (a.meet b).map (fun c => [.span c]) = some r at h
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c, rfl⟩

/-- Normalization reduces a call-free product to a single fused span. -/
theorem norm_closed_product (neg : Bool) (q : Rel) (p : List Rel)
    (hm : p ∈ norm neg q) (hc : (toRel p).calls = []) :
    ∃ s, p = [.span s] := by
  induction q generalizing neg p with
  | zero => simp [norm] at hm
  | span s =>
    simp only [norm, List.mem_singleton] at hm
    exact ⟨_, hm⟩
  | or a b ihA ihB =>
    simp only [norm, List.mem_append] at hm
    exact hm.elim (fun ha => ihA _ _ ha hc) (fun hb => ihB _ _ hb hc)
  | and a b ihA ihB =>
    simp only [norm, List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨p', hp, q', hq, hr⟩ := hm
    exact eq_single_span_of_mkAnd hr (ihA _ _ hp) (ihB _ _ hq) hc
  | seq a b ihA ihB =>
    cases neg with
    | false =>
      simp only [norm, List.mem_flatMap, List.mem_filterMap] at hm
      obtain ⟨p', hp, q', hq, hr⟩ := hm
      exact eq_single_span_of_joinSeq hr (ihA _ _ hp) (ihB _ _ hq) hc
    | true =>
      simp only [norm, List.mem_flatMap, List.mem_filterMap] at hm
      obtain ⟨p', hp, q', hq, hr⟩ := hm
      exact eq_single_span_of_joinSeq hr (ihB _ _ hp) (ihA _ _ hq) hc
  | conv a ih => exact ih (!neg) p hm hc
  | call n =>
    simp only [norm, List.mem_singleton] at hm
    rw [hm] at hc
    cases neg <;> simp [toRel, RelOf.calls] at hc

/-- A closed round consists exclusively of singleton spans, in emission order. -/
theorem products_eq_closed_round {P : Program} {q : Rel} {k : Nat}
    (hk : roundFinal P q k = true) :
    products P q k = (roundSpans P q k).map (fun s => [.span s]) := by
  unfold roundSpans
  have h (p : List Rel) (hp : p ∈ products P q k) :
      ∃ s, p = [.span s] :=
    norm_closed_product false (unfoldN P k q) p hp (roundFinal_iff.1 hk p hp)
  generalize products P q k = ps at h ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s, rfl⟩ := h p (List.mem_cons_self ..)
    have hrest : ∀ p ∈ ps, ∃ s, p = [.span s] := fun p hp' => h p (List.mem_cons_of_mem _ hp')
    have ht := ih hrest
    simpa only [List.flatMap_cons, toRel, derivs, List.singleton_append, List.map_cons] using
      congrArg (List.cons [.span s]) ht

end ClosedProducts

end RwLog.Optimized.EpochNormalize
