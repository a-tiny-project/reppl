import RePPL.Ch.Finite.Quote
import RePPL.Ch.TypeNotation

set_option autoImplicit false

namespace RePPL.Ch

open Problib.Probability

/-- Evidence that term-evaluator values admit quotation and decidable equality. -/
inductive Data : Ty → Type where
  | unit : Data (ty% Unit)
  | bool : Data (ty% 𝔹)
  | atom : Data (ty% String)
  | nat : Data (ty% ℕ)
  | real : Data (ty% ℝ)
  | nnreal : Data (ty% ℝ≥0)
  | product {left right : Ty} : Data left → Data right → Data (ty% left × right)

/-- A value of the term evaluator as value code. A real quotes as its term; a
term with no quotation refuses. -/
def Data.quoteFinite? {context : Ctx} :
    {ty : Ty} → Data ty → ty.denote Finite.base →
    Option (context ⊢ ty)
  | _, .unit, _ => some Val.unit
  | _, .bool, value => some (Val.bool value)
  | _, .atom, value => some (Val.atom value)
  | _, .nat, value => some (Val.nat value)
  | _, .real, value => Finite.quote? .real value
  | _, .nnreal, value => Finite.quoteNN? value.val
  | _, .product left right, value => do
      some (Val.pair (← left.quoteFinite? value.1) (← right.quoteFinite? value.2))

/-- Equality of values of the term evaluator, as terms. -/
def Data.finiteDecEq : {ty : Ty} → Data ty → DecidableEq (ty.denote Finite.base)
  | _, .unit => inferInstanceAs (DecidableEq Unit)
  | _, .bool => inferInstanceAs (DecidableEq Bool)
  | _, .atom => inferInstanceAs (DecidableEq String)
  | _, .nat => inferInstanceAs (DecidableEq Nat)
  | _, .real => inferInstanceAs (DecidableEq Finite.Term)
  | _, .nnreal => fun left right =>
      if equal : left.val = right.val then isTrue (Subtype.ext equal)
      else isFalse fun same => equal (congrArg Subtype.val same)
  | _, .product left right =>
      @instDecidableEqProd _ _ left.finiteDecEq right.finiteDecEq

end RePPL.Ch
