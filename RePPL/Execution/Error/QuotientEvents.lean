module

public import RePPL.Execution.Error.QuotientBounds
public import RePPL.Execution.RawTrace
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.QuotientEvents

open RePPL.Ch RePPL.Ch.Carrier.Domain
open Probability.Real.Construction.Dedekind

structure QuotientStages {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} (trace : RawTrace.Trace key) where
  numeratorInput : Fin trace.events.size
  denominatorInput : Fin trace.events.size
  division : Fin trace.events.size
  boundary : Fin trace.events.size
  numeratorBefore : numeratorInput.val ≤ division.val
  denominatorBefore : denominatorInput.val ≤ division.val
  boundaryAfter : division.val < boundary.val

theorem QuotientStages.distinct {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
    {trace : RawTrace.Trace key} (stages : QuotientStages trace) :
    stages.division ≠ stages.boundary := by
  intro equal
  have same := congrArg Fin.val equal
  have ordered := stages.boundaryAfter
  omega

structure QuotientArithmetic {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} {trace : RawTrace.Trace key}
    (stages : QuotientStages trace) where
  numerator : ProfileSemantics.RealWords
  denominator : ProfileSemantics.RealWords
  idealNumerator : DomainReal
  idealDenominator : DomainReal
  numeratorError : Rat
  denominatorError : Rat
  divisionError : Rat
  boundaryError : Rat
  floor : Rat
  magnitude : Rat
  quotient : Storage.WideWeight
  output : UInt64
  numeratorRelated : ValueRelations.ScalarError numeratorError numerator idealNumerator
  denominatorRelated : ValueRelations.ScalarError denominatorError denominator idealDenominator
  divisionLaw : QuotientBounds.PairDivisionLaw numerator denominator quotient divisionError
  boundaryLaw : CombineTrees.NarrowingWitness quotient output boundaryError
  floorBelow : le (selection.ofRat floor) idealDenominator
  margin : denominatorError < floor
  magnitudeNonnegative : 0 ≤ magnitude
  magnitudeBound : le (Probability.Analysis.Real.abs idealNumerator) (selection.ofRat magnitude)

def QuotientArithmetic.eventBudgets {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key} {stages : QuotientStages trace}
    (arithmetic : QuotientArithmetic stages) : List (Fin trace.events.size × Rat) :=
  [(stages.numeratorInput, arithmetic.numeratorError),
    (stages.denominatorInput, arithmetic.denominatorError),
    (stages.division, arithmetic.divisionError), (stages.boundary, arithmetic.boundaryError)]

@[trust_claim] theorem event_indexed_quotient_error {owner : Identity.ArtifactInstance}
    {key : Identity.RunKey owner} {trace : RawTrace.Trace key} {stages : QuotientStages trace}
    (arithmetic : QuotientArithmetic stages) :
    ValueRelations.ScalarError
      (arithmetic.boundaryError +
        (arithmetic.divisionError +
          QuotientBounds.quotientInputError arithmetic.numeratorError arithmetic.denominatorError
            arithmetic.floor arithmetic.magnitude))
      (.scalar arithmetic.output) (div arithmetic.idealNumerator arithmetic.idealDenominator) :=
  QuotientBounds.quotient_with_boundary arithmetic.divisionLaw arithmetic.boundaryLaw
    arithmetic.numeratorRelated arithmetic.denominatorRelated arithmetic.floorBelow
    arithmetic.margin arithmetic.magnitudeNonnegative arithmetic.magnitudeBound

end RePPL.Execution.Error.QuotientEvents
