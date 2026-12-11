import RwLogAnswers.Model
import RwLogAnswers.Columns

/-! Each retained zipper decision contributes exactly its selected
projection and, at a shared coordinate, one scoped matching equation. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_answers RwLog

abbrev ScopedId := Bool × Usize
abbrev ScopedColumn := Usize × ScopedId
abbrev ScopedEquation := ScopedId × ScopedId

/-- A traversal of actual extracted decisions. The Boolean distinguishes
the two local scopes until the term assignments are combined. -/
inductive MergeTrace : List NativeColumn → List NativeColumn → List ScopedColumn → List ScopedEquation → Prop where
  | finished : MergeTrace [] [] [] []
  | left {l : NativeColumn} {ls rs : List NativeColumn}
      {out : List ScopedColumn} {eqs : List ScopedEquation} :
      columns.merge (some l) rs.head? = .ok (.Left l) →
      MergeTrace ls rs out eqs →
      MergeTrace (l :: ls) rs ((l.1, (false, l.2)) :: out) eqs
  | right {r : NativeColumn} {ls rs : List NativeColumn}
      {out : List ScopedColumn} {eqs : List ScopedEquation} :
      columns.merge ls.head? (some r) = .ok (.Right r) →
      MergeTrace ls rs out eqs →
      MergeTrace ls (r :: rs) ((r.1, (true, r.2)) :: out) eqs
  | shared {l r : NativeColumn} {ls rs : List NativeColumn}
      {out : List ScopedColumn} {eqs : List ScopedEquation} :
      columns.merge (some l) (some r) = .ok (.Shared l r.2) →
      MergeTrace ls rs out eqs →
      MergeTrace (l :: ls) (r :: rs) ((l.1, (false, l.2)) :: out) (((false, l.2), (true, r.2)) :: eqs)

def decodeColumn (decode : Usize → Pat) (column : NativeColumn) : Column :=
  (column.1.val, decode column.2)

def decodeScope (left right : Usize → Pat) (id : ScopedId) : Pat :=
  if id.1 then right id.2 else left id.2

def decodeProjected (left right : Usize → Pat) (column : ScopedColumn) : Column :=
  (column.1.val, decodeScope left right column.2)

def decodeEquation (left right : Usize → Pat) (eq : ScopedEquation) : Pat × Pat :=
  (decodeScope left right eq.1, decodeScope left right eq.2)

theorem MergeTrace.decoded {ls rs : List NativeColumn} {cols : List ScopedColumn}
    {eqs : List ScopedEquation} (trace : MergeTrace ls rs cols eqs) (left right : Usize → Pat) :
    Merged (ls.map (decodeColumn left)) (rs.map (decodeColumn right))
      (cols.map (decodeProjected left right)) (eqs.map (decodeEquation left right)) := by
  induction trace with
  | finished => exact .empty
  | left _ _ ih => exact .left ih
  | right _ _ ih => exact .right ih
  | @shared l r ls rs out eqs recorded rest ih =>
    have selected := merge_spec (some l) (some r)
    rw [recorded] at selected
    have exactShared : MergeAt (some l) (some r) (.Shared l r.2) := (WP.spec_ok _).mp selected
    exact .shared exactShared.2.2 ih

/-- A completed ordering trace retains both instantiated operand constraints.
The receiver supplies one assignment over the already freshened scopes. -/
theorem MergeTrace.exact {ls rs : List NativeColumn} {cols : List ScopedColumn}
    {eqs : List ScopedEquation} (trace : MergeTrace ls rs cols eqs) (left right : Usize → Pat)
    (witness external : Assignment) :
    Eqns.Unifies witness (eqs.map (decodeEquation left right)) ∧
      ColumnsAt (cols.map (decodeProjected left right)) witness external ↔
    ColumnsAt (ls.map (decodeColumn left)) witness external ∧
      ColumnsAt (rs.map (decodeColumn right)) witness external :=
  (trace.decoded left right).exact witness external

end RwLogAnswers
