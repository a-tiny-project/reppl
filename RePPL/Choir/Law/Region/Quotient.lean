module

public import RePPL.Choir.Law.Region.Density
public import RePPL.Ch.Meaning.Safe.WeightQuotient
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Dialect.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Space.Types Probability
open Real.Construction.Dedekind

/-- Nonnegative division agrees with real division followed by the clamp,
including at a zero denominator. -/
@[trust_claim] theorem quotient_value (numerator denominator : Real.NNReal) :
    Real.NNReal.ofReal (div numerator.toReal denominator.toReal) =
      Real.NNReal.div numerator denominator :=
  Real.NNReal.ofReal_toReal (Real.NNReal.div numerator denominator)

/-- The explicit classifier quotient used by generated masses reads the
nonnegative quotient. Its zero arm supplies the zero-denominator case. -/
@[trust_claim] theorem meaning_quotient {context : Ctx}
    (numerator denominator : Val context (.real .nonneg))
    (numeratorSafe : Safe numerator Measure.Set.univ)
    (denominatorSafe : Safe denominator Measure.Set.univ)
    (safe : Safe (Code.weightQuotient numerator Renaming.id denominator) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (Code.weightQuotient numerator Renaming.id denominator) safe input =
      Real.NNReal.div (Safe.Meaning.meaning numerator numeratorSafe input)
        (Safe.Meaning.meaning denominator denominatorSafe input) :=
  Safe.WeightQuotient.meaning_div numerator Renaming.id denominator safe numeratorSafe
    denominatorSafe input input (fun _ => rfl)

end RePPL.Choir.Dialect.Region
