import RwLogVerified.FactorMeaning

namespace RwLogVerified.Closure
open Aeneas Aeneas.Std RwLog rwlog_certificate
open SourceCertificate (RawExpr RawProgram ExprAt sourceRel)
open DirectReference (sourceProgram)
open Factor (Ground Context InputAt)

abbrev Facts := Usize → Usize → Usize → Prop

def relation (ctx : Context) (f : Facts) (p : Usize) : PRel :=
  {pair | ∃ x y, f p x y ∧ Ground ctx x pair.1 ∧ Ground ctx y pair.2}

def Sound (ctx : Context) (raw : RawProgram) (tape : source.SourceTape) (f : Facts) :=
  ∀ {i e x y}, ExprAt tape i e → f i x y →
    ∃ l r, Ground ctx x l ∧ Ground ctx y r ∧ (l,r) ∈ (sourceProgram raw).pairs (sourceRel e)

def fires (f : Facts) (record : RelationalSource.Record) (x y m : Usize) : Prop :=
  let (op,a,b,_,_) := record
  if op = 1#u8 then x = a ∧ y = b else
  if op = 2#u8 then f a x y ∨ f b x y else
  if op = 3#u8 then f a x y ∧ f b x y else
  if op = 4#u8 then f a x m ∧ f b m y else
  if op = 5#u8 then f a y x else
  if op = 6#u8 then f a x y else False

def admissible (input : machine.Input) (record : RelationalSource.Record) : Prop :=
  let (op,a,b,first,last) := record
  op = 1#u8 → first = last ∧ input.term_ground.val[a.val]? = some true ∧
    input.term_ground.val[b.val]? = some true

def recordAt (input : machine.Input) (i : Usize) :=
  input.instructions.val[i.val]?.bind (RelationalSource.encode input.bodies.val)

def Closed (input : machine.Input) (f : Facts) :=
  ∀ (i : Usize), i.val < input.instructions.val.length →
    ∃ recd, recordAt input i = some recd ∧ admissible input recd ∧
      ∀ x y m : Usize, x.val ≤ input.terms.val.length → y.val ≤ input.terms.val.length →
        m.val ≤ input.terms.val.length → fires f recd x y m → f i x y

end RwLogVerified.Closure
