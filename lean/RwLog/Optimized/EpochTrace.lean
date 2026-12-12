import RwLog.Optimized.EpochReference
import RwLog.Optimized.EpochNormalize
import RwLog.Optimized.Observation
import Mathlib.Data.Nat.Find

/-!
# The epoch-1 evaluator and its current observation interface

The reference is pinned at commit `79098289dccd330bc81bae32ad5fc139009146f9`.
The historical evaluator definitions below use the historical syntax. Its
solver and span algebra use the shared kernel, whose definitions at the pin
are identical, by conjugating over the term and span representation.
-/

namespace RwLog.Epoch1

def Span.toSource (s : Span) : RwLog.Span :=
  ⟨s.l.toSource, s.r.toSource, s.c.map Term.toSource⟩

@[simp] theorem Span.toSource_ofSource (s : RwLog.Span) : (Span.ofSource s).toSource = s := by
  cases s
  simp [Span.ofSource, Span.toSource, List.map_map, Function.comp_def]

@[simp] theorem Span.ofSource_toSource (s : Span) : Span.ofSource s.toSource = s := by
  cases s
  simp [Span.ofSource, Span.toSource, List.map_map, Function.comp_def]

def Span.idSpan : Span := ⟨.var 0, .var 0, []⟩

def Span.swap (s : Span) : Span := ⟨s.r, s.l, s.c⟩

def Span.compose (a b : Span) : Option Span :=
  (a.toSource.compose b.toSource).map Span.ofSource

def Span.meet (a b : Span) : Option Span :=
  (a.toSource.meet b.toSource).map Span.ofSource

@[simp] theorem Span.ofSource_swap (a : RwLog.Span) : Span.ofSource a.swap = (Span.ofSource a).swap :=
  rfl

@[simp] theorem Span.compose_ofSource (a b : RwLog.Span) :
    (Span.ofSource a).compose (Span.ofSource b) = (a.compose b).map Span.ofSource := by
  simp [Span.compose]

@[simp] theorem Span.meet_ofSource (a b : RwLog.Span) :
    (Span.ofSource a).meet (Span.ofSource b) = (a.meet b).map Span.ofSource := by
  simp [Span.meet]

namespace Reference

/-- What a step does: it emits answers and moves to a new state, or reports
that it is done. `A` is the type of answers. -/
inductive StepOf (A : Type) (S : Type) where
  | emit (as : List A) (s : S)
  | done

/-- A step of a machine of the language: its answers are spans. -/
abbrev Step := StepOf Span

/-- A runtime: a deterministic small-step answer enumerator. -/
structure Runtime where
  State : Type
  init : Program → Rel → State
  step : State → Step State

namespace Runtime

variable (R : Runtime)

/-- Run for `n` steps: the answers emitted, and whether the run reported
that it is done. -/
def run : R.State → Nat → List Span × Bool
  | _, 0 => ([], false)
  | s, n + 1 =>
    match R.step s with
    | .emit as s' => let r := run s' n; (as ++ r.1, r.2)
    | .done => ([], true)

/-- The observable trace of the first `n` steps: what each step emitted,
in order, ending at the step that reported it is done. -/
def trace : R.State → Nat → List (List Span)
  | _, 0 => []
  | s, n + 1 =>
    match R.step s with
    | .emit as s' => as :: trace s' n
    | .done => []

/-- Answers emitted within the first `n` steps. -/
def emitted (s : R.State) (n : Nat) : List Span := (R.run s n).1

/-- The run reported that it is done within `n` steps. -/
def Halts (s : R.State) (n : Nat) : Prop := (R.run s n).2 = true

end Runtime

def idRel : Rel := .span Span.idSpan

/-- A chain of factors as an expression. -/
def toRel : List Rel → Rel
  | [] => idRel
  | [f] => f
  | f :: g :: fs => .seq f (toRel (g :: fs))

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

end Normalize

/-- The products of round `k`. -/
def products (P : Program) (q : Rel) (k : Nat) : List (List Rel) :=
  norm false (unfoldN P k q)

/-- The spans emitted in round `k`. -/
def roundSpans (P : Program) (q : Rel) (k : Nat) : List Span :=
  (products P q k).flatMap fun p => derivs (toRel p)

/-- Round `k` is final when no product contains a call. -/
def roundFinal (P : Program) (q : Rel) (k : Nat) : Bool :=
  (products P q k).all fun p => (toRel p).calls.isEmpty

structure State where
  P : Program
  q : Rel
  round : Nat
  queue : List Span

def State.start (P : Program) (q : Rel) (k : Nat) : State := ⟨P, q, k, roundSpans P q k⟩

def step (st : State) : Step State :=
  match st.queue with
  | a :: rest => .emit [a] { st with queue := rest }
  | [] => if roundFinal st.P st.q st.round then .done else .emit [] (State.start st.P st.q (st.round + 1))

abbrev runtime : Runtime where
  State := State
  init P q := State.start P q 0
  step := step

/-- The historical machine's finite termination predicate. -/
def Terminates (P : Program) (q : Rel) : Prop := ∃ n, runtime.Halts (runtime.init P q) n

end Reference

end RwLog.Epoch1

namespace RwLog.Optimized.EpochTrace

open EpochNormalize

open Epoch1 (ofProgram ofRel)

private theorem toRel_map (p : List Rel) :
    Epoch1.Reference.toRel (p.map ofRel) = ofRel (toRel p) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y p =>
      simpa only [List.map_cons, Epoch1.Reference.toRel, toRel, ofRel] using
        (congrArg (Epoch1.RelOf.seq (ofRel x)) ih)

private theorem unfold_map (P : Program) (q : Rel) :
    Epoch1.Reference.unfold (ofProgram P) (ofRel q) = ofRel (unfold P q) := by
  induction q <;>
    simp_all [Epoch1.Reference.unfold, unfold, ofRel, Epoch1.body_ofProgram]

private theorem unfoldN_map (P : Program) (k : Nat) (q : Rel) :
    Epoch1.Reference.unfoldN (ofProgram P) k (ofRel q) = ofRel (unfoldN P k q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Epoch1.Reference.unfoldN, unfoldN, Function.iterate_succ_apply,
      Function.iterate_succ_apply, unfold_map]
    exact ih _

private theorem joinSeq_map (p q : List Rel) :
    Epoch1.Reference.joinSeq (p.map ofRel) (q.map ofRel) = (joinSeq p q).map (List.map ofRel) := by
  cases q with
  | nil => simp [Epoch1.Reference.joinSeq, joinSeq]
  | cons b q =>
    cases hp : p.getLast? with
    | none => simp [Epoch1.Reference.joinSeq, joinSeq, hp]
    | some a =>
      cases a <;> cases b <;>
        simp [Epoch1.Reference.joinSeq, joinSeq, hp, ofRel, Option.map_map, Function.comp_def]

private theorem mkAnd_map (p q : List Rel) :
    Epoch1.Reference.mkAnd (p.map ofRel) (q.map ofRel) = (mkAnd p q).map (List.map ofRel) := by
  have hcons (a : Rel) (r : List Rel) :
      Epoch1.Reference.toRel (ofRel a :: r.map ofRel) = ofRel (toRel (a :: r)) :=
    toRel_map (a :: r)
  cases p with
  | nil =>
    simp only [List.map_nil, Epoch1.Reference.mkAnd, mkAnd, toRel_map, Option.map_some,
      List.map_cons, ofRel]
    rfl
  | cons a p =>
    cases q with
    | nil =>
      have hleft := hcons a p
      simp only [List.map_cons, List.map_nil, Epoch1.Reference.mkAnd]
      split
      · contradiction
      · simp only [mkAnd, Option.map_some, List.map_cons, List.map_nil, ofRel, hleft]
        rfl
    | cons b q =>
      cases p with
      | cons x p =>
        have hleft := hcons a (x :: p)
        simp only [List.map_cons] at hleft
        simp only [List.map_cons, Epoch1.Reference.mkAnd]
        split <;> simp_all [mkAnd, ofRel]
      | nil =>
        cases q with
        | cons x q =>
          have hright := hcons b (x :: q)
          simp only [List.map_cons] at hright
          simp only [List.map_cons, List.map_nil, Epoch1.Reference.mkAnd]
          split <;> simp_all [Epoch1.Reference.toRel, mkAnd, toRel, ofRel]
        | nil =>
          cases a <;> cases b <;>
            simp [Epoch1.Reference.mkAnd, mkAnd, Epoch1.Reference.toRel, toRel, ofRel,
              Option.map_map, Function.comp_def]

private theorem cross_map {A B : Type} (f : A → B) (l r : List A) (g : A → A → Option A)
    (g' : B → B → Option B) (h : ∀ a b, g' (f a) (f b) = (g a b).map f) :
    (l.map f).flatMap (fun a => (r.map f).filterMap (g' a)) =
      (l.flatMap fun a => r.filterMap (g a)).map f := by
  simp only [List.flatMap_map, List.filterMap_map, List.map_flatMap,
    List.map_filterMap, Function.comp_def, h]

private theorem norm_map (neg : Bool) (q : Rel) :
    Epoch1.Reference.norm neg (ofRel q) = (norm neg q).map (List.map ofRel) := by
  induction q generalizing neg with
  | zero => rfl
  | span a => cases neg <;> rfl
  | or a b ihA ihB =>
    simp only [ofRel, Epoch1.Reference.norm, norm, ihA, ihB, List.map_append]
  | and a b ihA ihB =>
    simp only [ofRel, Epoch1.Reference.norm, norm, ihA, ihB]
    exact cross_map _ _ _ _ _ mkAnd_map
  | seq a b ihA ihB =>
    cases neg <;> simp only [ofRel, Epoch1.Reference.norm, norm, ihA, ihB] <;>
      exact cross_map _ _ _ _ _ joinSeq_map
  | conv a ih => exact ih (!neg)
  | call n => cases neg <;> rfl

private theorem derivs_map (q : Rel) :
    Epoch1.Reference.derivs (ofRel q) = (derivs q).map Epoch1.Span.ofSource := by
  induction q with
  | zero => rfl
  | span a => rfl
  | or a b ihA ihB =>
    simp only [ofRel, Epoch1.Reference.derivs, derivs, ihA, ihB, List.map_append]
  | and a b ihA ihB =>
    simp only [ofRel, Epoch1.Reference.derivs, derivs, ihA, ihB]
    exact cross_map _ _ _ _ _ Epoch1.Span.meet_ofSource
  | seq a b ihA ihB =>
    simp only [ofRel, Epoch1.Reference.derivs, derivs, ihA, ihB]
    exact cross_map _ _ _ _ _ Epoch1.Span.compose_ofSource
  | conv a ih =>
    simp only [ofRel, Epoch1.Reference.derivs, derivs, ih, List.map_map, Function.comp_def,
      Epoch1.Span.ofSource_swap]
  | call n => rfl

private theorem products_map (P : Program) (q : Rel) (k : Nat) :
    Epoch1.Reference.products (ofProgram P) (ofRel q) k =
      (products P q k).map (List.map ofRel) := by
  simp only [Epoch1.Reference.products, products, unfoldN_map, norm_map]

/-- The historical round emits exactly the translated current port's spans. -/
theorem roundSpans_map (P : Program) (q : Rel) (k : Nat) :
    Epoch1.Reference.roundSpans (ofProgram P) (ofRel q) k =
      (roundSpans P q k).map Epoch1.Span.ofSource := by
  simp only [Epoch1.Reference.roundSpans, roundSpans, products_map, List.flatMap_map,
    List.map_flatMap, toRel_map, derivs_map]

/-- The historical round and its port finish under the same condition. -/
theorem roundFinal_eq (P : Program) (q : Rel) (k : Nat) :
    Epoch1.Reference.roundFinal (ofProgram P) (ofRel q) k = roundFinal P q k := by
  simp only [Epoch1.Reference.roundFinal, roundFinal, products_map, List.all_map,
    Function.comp_def, toRel_map, Epoch1.calls_ofRel]

structure State where
  P : Program
  q : Rel
  round : Nat
  queue : List Span

def State.start (P : Program) (q : Rel) (k : Nat) : State := ⟨P, q, k, roundSpans P q k⟩

/-- The historical queue transitions, with the completed round as a current final report. -/
def step (st : State) : StepOf Span State :=
  match st.queue with
  | a :: rest => .emit [a] { st with queue := rest }
  | [] =>
    if roundFinal st.P st.q st.round then .done (roundSpans st.P st.q st.round)
    else .emit [] (State.start st.P st.q (st.round + 1))

abbrev runtime : Runtime where
  Ans := Span
  State := State
  init P q := State.start P q 0
  step := step

private def State.reference (st : State) : Epoch1.Reference.State :=
  ⟨ofProgram st.P, ofRel st.q, st.round, st.queue.map Epoch1.Span.ofSource⟩

private theorem reference_start (P : Program) (q : Rel) (k : Nat) :
    (State.start P q k).reference = Epoch1.Reference.State.start (ofProgram P) (ofRel q) k := by
  simp only [State.reference, State.start, Epoch1.Reference.State.start, roundSpans_map]

private theorem reference_run (st : State) (n : Nat) :
    Epoch1.Reference.runtime.run st.reference n =
      ((runtime.run st n).1.map Epoch1.Span.ofSource, (runtime.run st n).2.isSome) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    obtain ⟨P, q, k, answers⟩ := st
    cases answers with
    | nil =>
      cases h : roundFinal P q k <;>
        simp only [Epoch1.Reference.Runtime.run, Epoch1.Reference.runtime, Epoch1.Reference.step,
          State.reference, List.map_nil, roundFinal_eq, h, Runtime.run, runtime, step,
          Bool.false_eq_true, ite_false, ite_true, Option.isSome_some]
      rw [← reference_start]
      change Epoch1.Reference.runtime.run (State.start P q (k + 1)).reference n =
        ((runtime.run (State.start P q (k + 1)) n).1.map Epoch1.Span.ofSource,
          (runtime.run (State.start P q (k + 1)) n).2.isSome)
      exact ih _
    | cons a answers =>
      simp only [Epoch1.Reference.Runtime.run, Epoch1.Reference.runtime, Epoch1.Reference.step,
        State.reference, List.map_cons, Runtime.run, runtime, step, List.cons_append, List.nil_append]
      have h := ih ⟨P, q, k, answers⟩
      exact congrArg (fun result => (Epoch1.Span.ofSource a :: result.1, result.2)) h

theorem emitted_map (P : Program) (q : Rel) (n : Nat) :
    Epoch1.Reference.runtime.emitted (Epoch1.Reference.runtime.init (ofProgram P) (ofRel q)) n =
      (runtime.emitted (runtime.init P q) n).map Epoch1.Span.ofSource := by
  have h := congrArg Prod.fst (reference_run (State.start P q 0) n)
  simpa only [reference_start, Epoch1.Reference.Runtime.emitted, Runtime.emitted,
    Epoch1.Reference.runtime, runtime] using h

theorem halts_iff (P : Program) (q : Rel) (n : Nat) :
    Epoch1.Reference.runtime.Halts (Epoch1.Reference.runtime.init (ofProgram P) (ofRel q)) n ↔
      runtime.Halts (runtime.init P q) n := by
  have h := congrArg Prod.snd (reference_run (State.start P q 0) n)
  change (Epoch1.Reference.runtime.run (Epoch1.Reference.State.start (ofProgram P) (ofRel q) 0) n).2 =
    true ↔ (runtime.run (State.start P q 0) n).2.isSome = true
  rw [reference_start] at h
  rw [h]

/-- The current observation interface preserves the pinned predicate for finite termination. -/
theorem terminates_iff_reference (P : Program) (q : Rel) :
    Epoch1.Reference.Terminates (ofProgram P) (ofRel q) ↔ runtime.Terminates P q :=
  exists_congr (halts_iff P q)

private def referenceEvents : List (Shown Span) → List (List Epoch1.Span)
  | [] => []
  | .final _ :: _ => []
  | .answers answers :: rest => answers.map Epoch1.Span.ofSource :: referenceEvents rest

private theorem reference_trace (st : State) (n : Nat) :
    Epoch1.Reference.runtime.trace st.reference n = referenceEvents (runtime.trace st n) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    obtain ⟨P, q, k, answers⟩ := st
    cases answers with
    | nil =>
      cases h : roundFinal P q k <;>
        simp only [Epoch1.Reference.Runtime.trace, Epoch1.Reference.runtime, Epoch1.Reference.step,
          State.reference, List.map_nil, roundFinal_eq, h, Runtime.trace, runtime, step,
          Bool.false_eq_true, ite_false, ite_true, referenceEvents]
      rw [← reference_start]
      exact congrArg (List.cons []) (ih (State.start P q (k + 1)))
    | cons a answers =>
      simp only [Epoch1.Reference.Runtime.trace, Epoch1.Reference.runtime, Epoch1.Reference.step,
        State.reference, List.map_cons, Runtime.trace, runtime, step, referenceEvents]
      have h := ih ⟨P, q, k, answers⟩
      exact congrArg (List.cons [Epoch1.Span.ofSource a]) h

/-- The same ordered batches, including empty transitions, appear at each step. -/
theorem trace_map (P : Program) (q : Rel) (n : Nat) :
    Epoch1.Reference.runtime.trace (Epoch1.Reference.runtime.init (ofProgram P) (ofRel q)) n =
      referenceEvents (runtime.trace (runtime.init P q) n) := by
  have h := reference_trace (State.start P q 0) n
  simpa only [reference_start, Epoch1.Reference.runtime, runtime] using h

section Correctness

variable {P : Program} {q : Rel}

private theorem run_queue (st : State) (n : Nat) :
    runtime.run st (st.queue.length + n) =
      (st.queue ++ (runtime.run { st with queue := [] } n).1,
        (runtime.run { st with queue := [] } n).2) := by
  obtain ⟨P, q, k, l⟩ := st
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons]
    rw [show l.length + 1 + n = (l.length + n) + 1 by omega]
    simp only [Runtime.run, runtime, step]
    simp only [runtime] at ih
    rw [ih]; rfl

private theorem run_empty (P : Program) (q : Rel) (k n : Nat) :
    runtime.run ⟨P, q, k, []⟩ (n + 1) =
      if roundFinal P q k then ([], some (roundSpans P q k)) else runtime.run (State.start P q (k + 1)) n := by
  cases hk : roundFinal P q k <;> simp [Runtime.run, runtime, step, hk]

private theorem run_start_final {k : Nat} (hk : roundFinal P q k = true) :
    runtime.run (State.start P q k) ((roundSpans P q k).length + 1) = (roundSpans P q k, some (roundSpans P q k)) := by
  have := run_queue (State.start P q k) 1
  simp only [State.start] at this ⊢
  rw [this, run_empty, hk]
  simp

private theorem run_start_next {k : Nat} (hk : roundFinal P q k = false) (n : Nat) :
    runtime.run (State.start P q k) ((roundSpans P q k).length + 1 + n) =
      (roundSpans P q k ++ (runtime.run (State.start P q (k + 1)) n).1,
        (runtime.run (State.start P q (k + 1)) n).2) := by
  have := run_queue (State.start P q k) (1 + n)
  simp only [State.start] at this ⊢
  rw [Nat.add_assoc, this, Nat.add_comm 1 n, run_empty]
  simp [hk, State.start]

/-- Reaching round `k`, when no earlier round is final. -/
private theorem reach (k : Nat) (hk : ∀ j < k, roundFinal P q j = false) :
    ∃ N pre, k ≤ N ∧ ∀ n, runtime.run (State.start P q 0) (N + n) =
      (pre ++ (runtime.run (State.start P q k) n).1, (runtime.run (State.start P q k) n).2) := by
  induction k with
  | zero => exact ⟨0, [], le_rfl, fun n => by simp⟩
  | succ k ih =>
    obtain ⟨N, pre, hN, hrun⟩ := ih (fun j hj => hk j (by omega))
    refine ⟨N + ((roundSpans P q k).length + 1), pre ++ roundSpans P q k, by omega, fun n => ?_⟩
    rw [Nat.add_assoc, hrun, run_start_next (hk k (by omega))]
    simp

private theorem run_sound_aux : ∀ (n : Nat) (st : State),
    (∀ a ∈ st.queue, a ∈ roundSpans st.P st.q st.round) →
    ∀ a ∈ (runtime.run st n).1, ∃ j, a ∈ roundSpans st.P st.q j
  | 0, _, _, a, ha => by simp [Runtime.run] at ha
  | n + 1, ⟨P, q, k, l⟩, hst, a, ha => by
    cases l with
    | cons b l =>
      change a ∈ b :: (runtime.run ⟨P, q, k, l⟩ n).1 at ha
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨k, hst _ (List.mem_cons_self ..)⟩
      · exact run_sound_aux n ⟨P, q, k, l⟩ (fun x hx => hst x (List.mem_cons_of_mem _ hx)) a ha
    | nil =>
      rw [run_empty] at ha
      cases h : roundFinal P q k with
      | true => simp [h] at ha
      | false =>
        exact run_sound_aux n (State.start P q (k + 1)) (fun _ hx => hx) a (by simpa [h] using ha)

/-! ## The theorems -/

/-- Every emitted answer denotes only triples of the query. -/
theorem sound_tri {n : Nat} {a : Span} (ha : a ∈ runtime.emitted (runtime.init P q) n) :
    a.den ⊆ P.sem q := by
  obtain ⟨j, hj⟩ := run_sound_aux n (State.start P q 0) (fun x hx => hx) a ha
  exact roundSpans_sound hj

/-- Every derivable span is covered, as triples, by one emitted answer. -/
theorem complete_tri {s : Span} (hs : Derives P q s) :
    ∃ n, ∃ a ∈ runtime.emitted (runtime.init P q) n, s.den ⊆ a.den := by
  have hne := Span.den_nonempty s
  obtain ⟨d, hd⟩ := hs.derivesN
  have hex : ∃ j, roundFinal P q j = true ∨ j = d := ⟨d, Or.inr rfl⟩
  classical
  let j := Nat.find hex
  have hj : roundFinal P q j = true ∨ j = d := Nat.find_spec hex
  have hjd : j ≤ d := Nat.find_min' hex (Or.inr rfl)
  have hbefore : ∀ i < j, roundFinal P q i = false := by
    intro i hi
    have := Nat.find_min hex hi
    simp only [not_or] at this
    simpa using this.1
  obtain ⟨N, pre, _, hrun⟩ := reach j hbefore
  obtain ⟨a, ha, hsub⟩ := roundSpans_cover (n := d - j) (k := j)
    (by rw [Nat.sub_add_cancel hjd]; exact hd) hne
    (by rcases hj with h | h
        · exact Or.inr h
        · exact Or.inl (by omega))
  refine ⟨N + (roundSpans P q j).length, a, ?_, hsub⟩
  show a ∈ (runtime.run (State.start P q 0) _).1
  rw [hrun]
  have := run_queue (State.start P q j) 0
  rw [Nat.add_zero] at this
  change a ∈ pre ++ (runtime.run (State.start P q j) (State.start P q j).queue.length).1
  rw [this]
  simp [State.start, ha]

private theorem run_halted {st : State} {n : Nat} (h : runtime.Halts st n) (extra : Nat) :
    runtime.run st (n + extra) = runtime.run st n := by
  induction n generalizing st with
  | zero => simp [Runtime.Halts, Runtime.final, Runtime.run] at h
  | succ n ih =>
    have heq : n + 1 + extra = (n + extra) + 1 := by omega
    rw [heq]
    simp only [Runtime.run]
    unfold Runtime.Halts Runtime.final Runtime.run at h
    cases hs : step st with
    | done => rfl
    | emit answers st' =>
      simp only [hs] at h
      exact congrArg (fun r => (answers ++ r.1, r.2)) (ih h)

/-- Observe the consecutive pinned rounds through `start + fuel`. The step
count includes the last round's completion test. -/
theorem through_rounds (P : Program) (q : Rel) (start fuel : Nat)
    (earlier : ∀ k, start ≤ k → k < start + fuel → roundFinal P q k = false) :
    ∃ steps, fuel + 1 ≤ steps ∧
      runtime.run (State.start P q start) steps =
        ((List.range' start (fuel + 1)).flatMap (roundSpans P q),
          if roundFinal P q (start + fuel) then some (roundSpans P q (start + fuel)) else none) := by
  induction fuel generalizing start with
  | zero =>
    refine ⟨(roundSpans P q start).length + 1, by omega, ?_⟩
    have scanned := run_queue (State.start P q start) 1
    simp only [State.start] at scanned
    change runtime.run ⟨P, q, start, roundSpans P q start⟩ ((roundSpans P q start).length + 1) = _
    rw [scanned, show 1 = 0 + 1 from rfl, run_empty]
    by_cases final : roundFinal P q start = true
    · simp [final, List.range'_succ]
    · simp [Bool.eq_false_iff.mpr final, Runtime.run, List.range'_succ]
  | succ fuel ih =>
    have openRound := earlier start le_rfl (by omega)
    obtain ⟨steps, spent, observed⟩ := ih (start + 1) (fun k lo hi => earlier k (by omega) (by omega))
    refine ⟨(roundSpans P q start).length + 1 + steps, by omega, ?_⟩
    rw [run_start_next openRound, observed, show start + (fuel + 1) = start + 1 + fuel by omega]
    simp only [List.range'_succ (n := fuel + 1), List.flatMap_cons]

private theorem emitted_mono {state : State} {n m : Nat} (more : n ≤ m) :
    runtime.emitted state n <+: runtime.emitted state m := by
  induction n generalizing state m with
  | zero => exact List.nil_prefix
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases result : step state with
      | done => simp [Runtime.emitted, Runtime.run, runtime, result]
      | emit seen next =>
        have prefixProof := ih (state := next) (m := m) (by omega)
        obtain ⟨tail, exactList⟩ := prefixProof
        refine ⟨tail, ?_⟩
        simp only [Runtime.emitted, Runtime.run, runtime, result] at exactList ⊢
        rw [List.append_assoc, exactList]

/-- The pinned emitted list through any shorter prefix is included in the
selected prefix. A completed prefix includes every reference emission. -/
theorem emissions_covered {state : State} {n steps : Nat}
    (time : n ≤ steps ∨ runtime.Halts state steps) :
    runtime.emitted state n <+: runtime.emitted state steps := by
  by_cases before : n ≤ steps
  · exact emitted_mono before
  · have done := time.resolve_left before
    have after : steps ≤ n := by omega
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le after
    have stable := congrArg Prod.fst (run_halted done extra)
    change runtime.emitted state (steps + extra) = runtime.emitted state steps at stable
    rw [stable]

private theorem run_halted_eq {st : State} {n m : Nat}
    (hn : runtime.Halts st n) (hm : runtime.Halts st m) :
    runtime.run st n = runtime.run st m := by
  rcases le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (run_halted hn k).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact run_halted hm k

private theorem final_round_exists (st : State) (n : Nat) (h : runtime.Halts st n) :
    ∃ k, roundFinal st.P st.q k = true := by
  induction n generalizing st with
  | zero => simp [Runtime.Halts, Runtime.final, Runtime.run] at h
  | succ n ih =>
    obtain ⟨P, q, k, answers⟩ := st
    cases answers with
    | nil =>
      cases hk : roundFinal P q k with
      | true => exact ⟨k, hk⟩
      | false =>
        apply ih (State.start P q (k + 1))
        simpa [Runtime.Halts, Runtime.final, run_empty, hk] using h
    | cons a rest =>
      apply ih ⟨P, q, k, rest⟩
      exact h

private theorem first_final_round {k : Nat} (hk : roundFinal P q k = true)
    (hbefore : ∀ i < k, roundFinal P q i = false) :
    ∃ n pre, runtime.run (runtime.init P q) n =
      (pre ++ roundSpans P q k, some (roundSpans P q k)) := by
  obtain ⟨start, pre, _, hrun⟩ := reach k hbefore
  refine ⟨start + ((roundSpans P q k).length + 1), pre, ?_⟩
  change runtime.run (State.start P q 0) _ = _
  rw [hrun, run_start_final hk]

private theorem any_final_round (hex : ∃ k, roundFinal P q k = true) :
    ∃ n k pre, roundFinal P q k = true ∧
      runtime.run (runtime.init P q) n = (pre ++ roundSpans P q k, some (roundSpans P q k)) := by
  classical
  let k := Nat.find hex
  have hk : roundFinal P q k = true := Nat.find_spec hex
  have hbefore (i : Nat) (hi : i < k) : roundFinal P q i = false := by
    simpa using Nat.find_min hex hi
  obtain ⟨n, pre, hrun⟩ := first_final_round hk hbefore
  exact ⟨n, k, pre, hk, hrun⟩

/-- A finished prefix has already emitted the complete final round. -/
theorem halted_final {n : Nat} (h : runtime.Halts (runtime.init P q) n) :
    ∃ k, roundFinal P q k = true ∧
      runtime.final (runtime.init P q) n = some (roundSpans P q k) ∧
      ∀ a ∈ roundSpans P q k, a ∈ runtime.emitted (runtime.init P q) n := by
  have hex : ∃ k, roundFinal P q k = true := final_round_exists (State.start P q 0) n h
  obtain ⟨m, k, pre, hk, hm⟩ := any_final_round hex
  have hh : runtime.Halts (runtime.init P q) m := by
    simp [Runtime.Halts, Runtime.final, hm]
  have hr := (run_halted_eq h hh).trans hm
  exact ⟨k, hk, congrArg Prod.snd hr, fun a ha => by simp [Runtime.emitted, hr, ha]⟩

/-- The pinned termination witness is a finite depth whose normalization has no calls. -/
theorem terminates_iff_finalRound : runtime.Terminates P q ↔ ∃ k, roundFinal P q k = true := by
  constructor
  · exact fun ⟨n, h⟩ => final_round_exists (State.start P q 0) n h
  · intro hex
    obtain ⟨n, k, pre, _, hn⟩ := any_final_round hex
    exact ⟨n, by simp [Runtime.Halts, Runtime.final, hn]⟩

theorem exhaust_tri {n : Nat} (h : runtime.Halts (runtime.init P q) n) {s : Span}
    (hs : Derives P q s) : ∃ a ∈ runtime.emitted (runtime.init P q) n, s.den ⊆ a.den := by
  obtain ⟨k, hk, _, hall⟩ := halted_final h
  obtain ⟨d, hd⟩ := hs.derivesN
  obtain ⟨a, ha, hsub⟩ := roundSpans_cover (n := max d k - k) (k := k)
    (by rw [Nat.sub_add_cancel (le_max_right d k)]; exact hd.mono (le_max_left d k))
    s.den_nonempty (Or.inr hk)
  exact ⟨a, hall a ha, hsub⟩

theorem roundPairs_subset (k : Nat) :
    Answer.pairs P.sorts.interp (roundSpans P q k) ⊆ P.pairs q := by
  rw [ProgramOf.pairs, ProgramOf.semAt_eq]
  intro pair hp
  simp only [Answer.pairs, Set.mem_iUnion] at hp
  obtain ⟨a, ha, hpair⟩ := hp
  exact GRel.at_mono (roundSpans_sound ha) _ (by simpa only [Answer.den, Span.denAt_eq] using hpair)

/-- A finite final round is an exact completion certificate for the source query. -/
theorem roundPairs_eq_of_final {k : Nat} (hk : roundFinal P q k = true) :
    Answer.pairs P.sorts.interp (roundSpans P q k) = P.pairs q := by
  apply le_antisymm (roundPairs_subset k)
  intro pair hp
  obtain ⟨s, hderives, hpair⟩ := mem_pairs_iff_derives.1 hp
  obtain ⟨d, hd⟩ := hderives.derivesN
  obtain ⟨a, ha, hsub⟩ := roundSpans_cover (n := max d k - k) (k := k)
    (by rw [Nat.sub_add_cancel (le_max_right d k)]; exact hd.mono (le_max_left d k))
    s.den_nonempty (Or.inr hk)
  simp only [Answer.pairs, Set.mem_iUnion]
  refine ⟨a, ha, ?_⟩
  change pair ∈ a.denAt P.sorts.interp
  rw [Span.denAt_eq] at hpair ⊢
  exact GRel.at_mono hsub _ hpair

theorem emitted_span_sound {n : Nat} {a : Span} (ha : a ∈ runtime.emitted (runtime.init P q) n) :
    a.denAt P.sorts.interp ⊆ P.pairs q := by
  rw [ProgramOf.pairs, ProgramOf.semAt_eq, Span.denAt_eq]
  exact GRel.at_mono (sound_tri ha) _

theorem sound : runtime.Sound := fun _ _ _ _ _ ha => emitted_span_sound ha

theorem complete : runtime.Complete := by
  intro P q _ s hs
  obtain ⟨n, a, ha, hsub⟩ := complete_tri hs
  exact Or.inr ⟨n, a, ha, by
    change s.denAt P.sorts.interp ⊆ a.denAt P.sorts.interp
    rw [Span.denAt_eq, Span.denAt_eq]
    exact GRel.at_mono hsub _⟩

theorem coversDerivable : runtime.CoversDerivable := by
  intro P q _ s hs
  by_cases h : s.denAt P.sorts.interp = ∅
  · exact ⟨0, h ▸ Set.empty_subset _⟩
  · obtain ⟨n, a, ha, hsub⟩ := complete_tri hs
    refine ⟨n, fun p hp => ?_⟩
    simp only [Runtime.emittedPairs, Answer.pairs, Set.mem_iUnion]
    refine ⟨a, ha, ?_⟩
    change p ∈ a.denAt P.sorts.interp
    rw [Span.denAt_eq] at hp ⊢
    exact GRel.at_mono hsub _ hp

theorem honestExhaustion : runtime.HonestExhaustion := by
  intro P q hw n h
  change P.pairs q = runtime.emittedPairs P q n
  apply le_antisymm _ (runtime.emittedPairs_subset sound hw n)
  intro p hp
  obtain ⟨s, hs, hps⟩ := mem_pairs_iff_derives.1 hp
  obtain ⟨a, ha, hsub⟩ := exhaust_tri h hs
  simp only [Runtime.emittedPairs, Answer.pairs, Set.mem_iUnion]
  refine ⟨a, ha, ?_⟩
  change p ∈ a.denAt P.sorts.interp
  rw [Span.denAt_eq] at hps ⊢
  exact GRel.at_mono hsub _ hps

/-- The final report and the entire finished prefix have the same pair denotation. -/
theorem final_pairs_eq_emitted {n : Nat} {answers : List Span} (hw : P.WellFormed q)
    (h : runtime.final (runtime.init P q) n = some answers) :
    Answer.pairs P.sorts.interp answers = runtime.emittedPairs P q n := by
  have hh : runtime.Halts (runtime.init P q) n := by simp [Runtime.Halts, h]
  obtain ⟨k, hk, hfin, _⟩ := halted_final hh
  rw [h] at hfin
  injection hfin with heq
  rw [heq, roundPairs_eq_of_final hk]
  exact honestExhaustion P q hw n hh

theorem allEmittedPairs_eq_pairs (hw : P.WellFormed q) : runtime.allEmittedPairs P q = P.pairs q :=
  runtime.allEmittedPairs_eq sound coversDerivable hw

end Correctness

end RwLog.Optimized.EpochTrace
