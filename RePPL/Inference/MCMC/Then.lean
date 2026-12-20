module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Weighting
public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Then

open Probability.Measure
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact

variable {context : Ctx} {current : Ty} (environment : FirstOrderContext context)
  (currentType : FirstOrder current)

/-! #### Composing population steps -/

@[trust_claim] def thenProgram {middle final : Ty} (first : (context, current) ⊢ Prob middle)
    (second : (context, middle) ⊢ Prob final) : (context, current) ⊢ Prob final :=
  ch% do
    let middleValue ← first
    second.rename (Renaming.lift (Renaming.weaken current))

/-- Composed steps are safe everywhere when both steps are. -/
@[trust_claim] theorem thenFirstOrder {middle final : Ty} {middleType : FirstOrder middle}
    {finalType : FirstOrder final} {first : (context, current) ⊢ Prob middle}
    {second : (context, middle) ⊢ Prob final}
    (firstReading : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      middleType first)
    (secondReading : FirstOrderInterpretation (FirstOrderContext.cons middleType environment)
      finalType second) :
    FirstOrderInterpretation (FirstOrderContext.cons currentType environment) finalType
      (thenProgram first second) :=
  firstReading.bind (secondReading.rename (Renaming.lift (Renaming.weaken current))
    (FirstOrderContext.cons middleType (FirstOrderContext.cons currentType environment)))

/-- Composed steps at one environment, at any safe reading of the composite and
of both steps, compose their sections. -/
@[trust_claim] theorem then_kernel {middle final : Ty} {middleType : FirstOrder middle}
    {finalType : FirstOrder final} {first : (context, current) ⊢ Prob middle}
    {second : (context, middle) ⊢ Prob final}
    (reading : FirstOrderInterpretation (FirstOrderContext.cons currentType environment) finalType
      (thenProgram first second))
    (firstReading : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      middleType first)
    (secondReading : FirstOrderInterpretation (FirstOrderContext.cons middleType environment)
      finalType second)
    (input : Env base context) :
    Weighting.sectionAt reading.kernel input =
      (Weighting.sectionAt firstReading.kernel input).comp
        (Weighting.sectionAt secondReading.kernel input) := by
  have secondRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons middleType (FirstOrderContext.cons currentType environment)) finalType
      (second.rename (Renaming.lift (Renaming.weaken current))) := secondReading.rename _ _
  apply Kernel.ext
  intro value
  refine (Weighting.sectionAt_apply _ input value).trans ?_
  refine (FirstOrderInterpretation.kernel_bind firstReading secondRenamed (value, input)).trans ?_
  rw [Kernel.comp_apply]
  congr 1
  apply Kernel.ext
  intro middle
  refine (Kernel.precomp_apply _ _ _ middle).trans ?_
  rw [FirstOrderInterpretation.kernel_rename_apply secondRenamed secondReading, Renaming.eval_lift,
    Renaming.eval_weaken]
  exact (Weighting.sectionAt_apply _ input middle).symm

end RePPL.Inference.MCMC.Then
