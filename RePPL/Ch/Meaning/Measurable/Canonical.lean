module

public import RePPL.Ch.Surface.Canonical
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Measurable.Canonical

@[trust_claim] theorem inContext_measurable {ty : Syntax.Type.Ty} (canonical : Canonical ty)
    {context : Syntax.Core.Ctx} (environment : Carrier.Space.FirstOrderContext context)
    (result : Syntax.FirstOrder ty) :
    Space.ValueMeasurable environment result (canonical.inContext context)
      (canonical.inContext_pure context) :=
  Space.ValueMeasurable.rename (source := [])
    (sourceEnvironment := (True.intro : Carrier.Space.FirstOrderContext []))
    (Probability.Measure.MeasurableMap.from_discrete result.space
      (canonical.value.eval Carrier.Base.base canonical.pure))
    environment _

end RePPL.Ch.Meaning.Measurable.Canonical
