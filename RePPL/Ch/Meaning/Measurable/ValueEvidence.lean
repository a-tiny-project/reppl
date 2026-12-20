module

public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Refinement
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

/-! Pure first-order values carry their raw evaluation's measurability.
The evidence plan asks only for purity; it does not interpret code. -/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Measurable

/-- A pure source value together with its measurability. The law semantics
proves measurability directly from purity. -/
structure ValueEvidence {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (value : context ⊢ ty) : Type where
  pure : Syntax.Core.Pure value
  measurable : Space.ValueMeasurable environment result value pure

namespace ValueEvidence.Build

/-- Combine two plans and keep both premises, in source order. -/
def pairWith {First Second Target : Type} (combine : First → Second → Target)
    (first : Refinement.{1, 1} First) (second : Refinement.{1, 1} Second) :
    Refinement.{1, 1} Target :=
  (first.pair second).map fun bundle => combine bundle.1 bundle.2

end ValueEvidence.Build

/-- A pure value's measurability is determined by the law semantics. Unknown
purity remains an explicit premise, including at unsupported value forms. -/
@[trust_claim] abbrev ValueEvidence.build? {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (value : context ⊢ ty) : Refinement.{1, 1} (ValueEvidence environment result value) where
  Premise := PLift (Syntax.Core.Pure value)
  reconstruct evidence :=
    ⟨evidence.down, Evidence.valueMeasurable environment result value evidence.down⟩

/-- Once purity is supplied, no measurability premise remains. -/
@[trust_claim] abbrev _root_.RePPL.Ch.Meaning.Space.ValueMeasurable.build?
    {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (value : context ⊢ ty) (pure : Syntax.Core.Pure value) :
    Refinement.{0, 1} (Space.ValueMeasurable environment result value pure) :=
  Refinement.solved (Evidence.valueMeasurable environment result value pure)

end RePPL.Ch.Meaning.Measurable
