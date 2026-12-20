module

public import RePPL.Ch.Exact.Term
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Reading a term at a stated precision

An exact answer is a term, such as `exp (-1/2) / (exp (-1/2) + exp (-2))`. A
reader also wants its digits. `Term.reading digits` gives the term's enclosure
rounded outward to `digits` decimal places: two decimals that provably bound
the real the term names. The term stays the answer; the decimals are a reading
of it, and nothing downstream computes with them.
-/

set_option autoImplicit false

namespace RePPL.Ch.Exact.Term

open Probability.Real.Construction

/-- A decimal with a stated number of places: `scaled / 10^places`. -/
structure Decimal where
  scaled : Int
  places : Nat
  deriving DecidableEq, Repr

namespace Decimal

/-- The rational a decimal names. -/
def value (decimal : Decimal) : Rat := (decimal.scaled : Rat) / ((10 ^ decimal.places : Nat) : Rat)

def digitsOf (places : Nat) (magnitude : Nat) : String :=
  let whole := magnitude / 10 ^ places
  let fraction := toString (magnitude % 10 ^ places)
  if places = 0 then toString whole
  else
    toString whole ++
      "." ++
      String.ofList (List.replicate (places - fraction.length) '0') ++
      fraction

instance : ToString Decimal where
  toString decimal := (if decimal.scaled < 0 then "-" else "") ++
    digitsOf decimal.places decimal.scaled.natAbs

/-- The decimal at or below a rational, at `places` places. -/
def below (places : Nat) (value : Rat) : Decimal :=
  ⟨(value * ((10 ^ places : Nat) : Rat)).floor, places⟩

/-- The decimal at or above a rational, at `places` places. -/
def above (places : Nat) (value : Rat) : Decimal :=
  ⟨(value * ((10 ^ places : Nat) : Rat)).ceil, places⟩

private theorem scale_positive (places : Nat) : (0 : Rat) < ((10 ^ places : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.pow_pos (by decide))

@[trust_claim] theorem below_le (places : Nat) (value : Rat) : (below places value).value ≤ value :=
  (Probability.Analysis.Enclosure.div_le_iff_le_mul (scale_positive places)).mpr (Rat.floor_le _)

@[trust_claim] theorem le_above (places : Nat) (value : Rat) : value ≤ (above places value).value :=
  (Probability.Analysis.Enclosure.le_div_iff_mul_le (scale_positive places)).mpr Rat.le_ceil

end Decimal

namespace Term

/-- The term's enclosure rounded outward to `places` decimal places, or `none`
where the term has no enclosure. -/
def _root_.RePPL.Ch.Exact.Term.reading (places : Nat) (term : Term) : Option (Decimal × Decimal) :=
  (enclose? term).map fun interval =>
    (Decimal.below places interval.lo, Decimal.above places interval.hi)

/-- A reading bounds the real the term names. -/
@[trust_claim] theorem _root_.RePPL.Ch.Exact.Term.reading_sound {places : Nat} {term : Term}
    {lower upper : Decimal} (read : term.reading places = some (lower, upper)) :
    Dedekind.le (Dedekind.selection.ofRat lower.value) term.denote ∧
      Dedekind.le term.denote (Dedekind.selection.ofRat upper.value) := by
  unfold reading at read
  obtain ⟨interval, found, equal⟩ := Option.map_eq_some_iff.mp read
  cases equal
  have member := enclose?_sound term found
  exact ⟨Dedekind.le_trans ((Dedekind.ofRat_le_iff _ _).mpr (Decimal.below_le _ _)) member.1,
    Dedekind.le_trans member.2 ((Dedekind.ofRat_le_iff _ _).mpr (Decimal.le_above _ _))⟩

end Term

end RePPL.Ch.Exact.Term

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
