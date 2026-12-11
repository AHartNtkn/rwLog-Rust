import RwLog.Optimized.RankedContext

namespace RwLog.Optimized.RankedContext

open TermView (ScopedVar ScopedTerm)

@[simp] theorem ground_rename (closed : GTerm) (rename : ScopedVar → ScopedVar) :
    (ground closed).rename rename = ground closed := by
  induction closed with
  | var impossible => cases impossible
  | sym symbol => rfl
  | app left right hLeft hRight =>
    change Term.app ((ground left).rename rename) ((ground right).rename rename) =
      Term.app (ground left) (ground right)
    rw [hLeft, hRight]

/-- Renaming the tail leaves all sibling trees unchanged. -/
theorem plug_rename (frames : List Frame) (tail : ScopedTerm) (rename : ScopedVar → ScopedVar) :
    (plug frames tail).rename rename = plug frames (tail.rename rename) := by
  induction frames with
  | nil => rfl
  | cons item frames ih =>
    rw [plug_cons, plug_cons]
    cases item with
    | keepLeft closed =>
      change Term.app ((plug frames tail).rename rename) ((ground closed).rename rename) =
        Term.app (plug frames (tail.rename rename)) (ground closed)
      rw [ih, ground_rename]
    | keepRight closed =>
      change Term.app ((ground closed).rename rename) ((plug frames tail).rename rename) =
        Term.app (ground closed) (plug frames (tail.rename rename))
      rw [ih, ground_rename]

end RwLog.Optimized.RankedContext
