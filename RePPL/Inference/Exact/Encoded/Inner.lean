module

public import RePPL.Inference.Exact.Encoded
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! Exact inner answers deliver ordinary Church values. A mass reads its
existing scalar exhibit; a density applies one explicitly selected version.
The request's encoding determines where either scalar is justified. -/

set_option autoImplicit false

universe u

namespace RePPL.Inference.Continuous

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Probability.Measure Probability.Real
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty} {grade : Grade}
  {environment : FirstOrderContext context} {result : FirstOrder ty}
  {program : Code context grade ty} {encoding : Exact.Encoded.Encoding source environment}
  {reference : Kernel source result.space}

namespace Encoded.ChurchDensityAnswer

/-- Apply the point to the head variable of a named exact density version. -/
@[trust_claim] def _root_.RePPL.Inference.Exact.Encoded.ChurchDensityAnswer.densityAt
    (answer : Exact.Encoded.ChurchDensityAnswer source environment result grade program reference
      encoding)
    (point : Val context ty) : Val context (.real .nonneg) :=
  answer.exhibit.value.subst (Substitution.single point)

/-- Substitution of a pure point keeps the density scalar executable. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Encoded.ChurchDensityAnswer.densityAt_pure
    (answer : Exact.Encoded.ChurchDensityAnswer source environment result grade program reference
      encoding)
    (point : Val context ty) (pure : Core.Pure point) :
    Core.Pure (Exact.Encoded.ChurchDensityAnswer.densityAt answer point) :=
  Phrase.admitted_subst _ (Substitution.Admits.single fun _ => pure) answer.exhibit.evidence.pure

/-- The scalar is the selected density version at the encoded parameter and
the supplied point. No pointwise uniqueness of density versions is assumed. -/
@[trust_claim] theorem _root_.RePPL.Inference.Exact.Encoded.ChurchDensityAnswer.densityAt_correct
    (answer : Exact.Encoded.ChurchDensityAnswer source environment result grade program reference
      encoding)
    (point : Val context ty) (pure : Core.Pure point) (parameter : α) :
    ENNReal.finite ((Exact.Encoded.ChurchDensityAnswer.densityAt answer point).eval
        Carrier.Base.base (Exact.Encoded.ChurchDensityAnswer.densityAt_pure answer point pure)
        (encoding.encode parameter)) =
      answer.witness parameter (point.eval Carrier.Base.base pure (encoding.encode parameter)) := by
  let images : ∀ {other : Ty} (boundVar : Var (ty :: context) other),
      Core.Pure (Substitution.single point boundVar) := fun boundVar => by
    cases boundVar with
    | head => exact pure
    | tail boundVar => exact (environment.lookup boundVar).total
  have evaluated := eval_subst_pure answer.exhibit.evidence.pure (Substitution.single point) images
    (subst_pure answer.exhibit.evidence.pure (Substitution.single point) images)
    (encoding.encode parameter)
  have input :=
    Substitution.eval_single Carrier.Base.base point pure images (encoding.encode parameter)
  exact (congrArg ENNReal.finite
      (evaluated.trans (congrArg
        (answer.exhibit.value.eval Carrier.Base.base answer.exhibit.evidence.pure) input))).trans
    (answer.realization parameter _)

end Encoded.ChurchDensityAnswer

end RePPL.Inference.Continuous
