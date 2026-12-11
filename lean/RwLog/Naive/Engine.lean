import RwLog.Trusted.Runtime

/-!
# Naive evaluation

Each round enumerates all derivable spans up to a given call depth.
Calls at the depth limit are left unexplored. The next round starts over at
one greater depth. A round with no unexplored calls supplies the final report.
-/

namespace RwLog.Naive

/-- The spans at this depth and whether every call was explored. -/
def round (P : Program) (depth : Nat) (q : Rel) : List Span × Bool :=
  match q with
  | .zero => ([], true)
  | .span s => ([s], true)
  | .or a b =>
    let left := round P depth a
    let right := round P depth b
    (left.1 ++ right.1, left.2 && right.2)
  | .seq a b =>
    let left := round P depth a
    let right := round P depth b
    (left.1.flatMap (fun s => right.1.filterMap (Span.compose s)), left.2 && right.2)
  | .and a b =>
    let left := round P depth a
    let right := round P depth b
    (left.1.flatMap (fun s => right.1.filterMap (Span.meet s)), left.2 && right.2)
  | .conv a =>
    let left := round P depth a
    (left.1.map Span.swap, left.2)
  | .call n =>
    match depth with
    | 0 => ([], false)
    | k + 1 => round P k (P.body n)
termination_by (depth, sizeOf q)

inductive State where
  | search (P : Program) (q : Rel) (depth : Nat)
  | finished (answers : List Span)

def step : State → StepOf Span State
  | .search P q depth =>
    let result := round P depth q
    .emit result.1 (if result.2 then .finished result.1 else .search P q (depth + 1))
  | .finished answers => .done answers

abbrev runtime : Runtime where
  Ans := Span
  State := State
  init P q := .search P q 0
  step := step

end RwLog.Naive
