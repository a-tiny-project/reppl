module

public import RePPL.Inference.Exact.Presentation.Joint
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# Kernel presentations of Church programs

A Church presentation read through an encoder of the request's inputs is a
presentation of the encoded program's kernel in probability's sense. Its trace is
the first-order trace type, its joint the joint program's kernel and its return
the Church return evaluated at the encoded input. `presentationPlan` pairs the
program's interpretation with that presentation, so a transport rule can move
answers between them.
-/

namespace RePPL.Inference.Exact.Presentation.Kernel

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ctx} {grade : Grade} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty} {program : Code context grade ty}

/-- The encoded return is jointly measurable in the input and the trace. -/
@[trust_claim] theorem encodedReturn_measurable
    (presentation : Joint.ChurchPresentation environment result program) {α : Type}
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    MeasurableMap (Space.product source presentation.traceType.space) result.space
      (fun pair => presentation.evidence.returnMap (encode pair.1, pair.2)) :=
  MeasurableMap.comp presentation.evidence.returnMap_measurable
    (Space.pair_measurable (MeasurableMap.comp measurable (Space.first_measurable _ _))
      (Space.second_measurable _ _))

/-- The kernel-layer presentation of the encoded program's kernel. -/
@[implicit_reducible, trust_claim] noncomputable def
    _root_.RePPL.Inference.Exact.Presentation.Joint.ChurchPresentation.toPresentation
    (presentation : Joint.ChurchPresentation environment result program)
    (interpretation : FirstOrderInterpretation environment result program) {α : Type}
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Kernel.Presentation.{0, 0, 0} ((interpretation).kernel.precomp encode measurable) where
  Trace := presentation.trace.denote base
  space := presentation.traceType.space
  joint := (presentation.evidence.jointInterpretation).kernel.precomp encode measurable
  finite := presentation.evidence.jointInterpretation.kernel_isSFinite.precomp encode measurable
  ret := fun pair => presentation.evidence.returnMap (encode pair.1, pair.2)
  measurable := encodedReturn_measurable presentation encode measurable
  presents := fun input =>
    Joint.joint_pushforward presentation.evidence interpretation (encode input)

/-- Plan a program's interpretation together with a presentation of its
encoded kernel. The interpretation is the one the joint evidence determines,
so the plan asks nothing beyond `jointPlan`'s premises. -/
@[trust_claim] noncomputable def presentationPlan (policy : Joint.JointPolicy)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (program : Code context grade ty) {α : Type} {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Refinement.{2, 1} ((interpretation : FirstOrderInterpretation environment result program) ×'
      Kernel.Presentation.{0, 0, 0} ((interpretation).kernel.precomp encode measurable)) :=
  (Joint.jointPlan policy program environment result).map fun presentation =>
    ⟨presentation.evidence.sourceInterpretation,
      presentation.toPresentation presentation.evidence.sourceInterpretation encode measurable⟩

end RePPL.Inference.Exact.Presentation.Kernel
