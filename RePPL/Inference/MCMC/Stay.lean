module
public meta import RePPL.Inference.Core.Decompose.Registry
import RePPL.Inference.Core.Decompose.Registry
public import RePPL.Api

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.MCMC.Request
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Stay

open Probability.Measure
open RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning

variable {context : Ctx} {state : Ty} {environment : FirstOrderContext context}
  {stateType : FirstOrder state}
  {α : Type} {source : Space α} {encoding : Encoding source environment}

/-- The identity kernel leaves every target fixed at any encoding: the refresh
that changes nothing, without first-order carrier restrictions. -/
@[macro_inline] def stayInvariantAt {X : Core.Law.QSpace.{0}}
    {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}
    {grade : Grade} {target : Code context grade state}
    (targetSafe : Safe target Probability.Measure.Set.univ) :
    Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode state) target :=
  MCMC.Invariant.Law.stayAt targetSafe

/-- The identity kernel leaves every target invariant: the refresh that
changes nothing. -/
@[macro_inline, explicit_cut] def stayInvariant {grade : Grade} {target : Code context grade state}
    (targetMeaning : FirstOrderInterpretation environment stateType target) :
    MCMC.Request.Encoded.InvariantAnswer source environment target encoding :=
  stayInvariantAt (encode := Exact.Encoded.lawEncoding encoding.measurable) targetMeaning.safe


end RePPL.Inference.MCMC.Stay
