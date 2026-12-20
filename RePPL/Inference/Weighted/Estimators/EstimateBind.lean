module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.Weighted.Estimators.Estimate
public import RePPL.Inference.Weighted.Estimators.Collapsed
public import RePPL.Inference.Density.Densities.Joint
public import RePPL.Inference.Density.Densities.Retained
public import Probability.Measure.Kernel.Density.Rules
public import Probability.Inference.Density
public import Probability.QuasiBorel.SFinite.Product
public import Probability.QuasiBorel.SFinite.Coupling.Swap
meta import Trust.Claim

@[expose] public section

/-! Density estimates of binds.

The density of `x ← P; K` at `y` integrates `K`'s density at `y` over
`x`. The exact rule `densityBind` asks for executable code computing that
integral. A density estimate instead draws `x` and reads the continuation
estimate there. Each rule keeps its exact twin's reference and encoding and,
where both construct code, its code former. Each conclusion is spelled in
literal program syntax.

* `estimateJoint` (forward): a pair drawn one coordinate after the other,
  against the product of the references. Its code is `Joint.lean`'s
  `jointDensityCode`, which runs the second estimate without reading the
  first's result, so the two are independent given the pair. At exact premises
  it delivers `jointRealizer`'s code.
* `estimateCollapsed` (back): a draw kept after a block open in it. The prior's
  estimate times a properly weighted block sampler's weight, which estimates the
  block's mass. `collapsed` is its exact twin with the mass as code, and is not
  registered.
* `massOfWeighted` (back): the same program against the prior's own law,
  where the prior's density is the unit and the block's weight alone is the
  estimate.
* `estimateMarginal` (down): a bind that keeps only the continuation's result.
  A properly weighted sampler for the first draw, weighted, times the
  continuation's estimate at the draw. Its exact twin `densityBind` asks for a separate exact prefix integral.
* `estimateChain`: the change of reference through an intermediate program.
  No goal determines that program, so it is not registered.
* `estimateOfLift`: a probability program lifted to grade `sfin`, whose law
  `lift` keeps, so the program's own estimate answers. Its properly weighted
  twin is `liftWeighted` (`Prefixes.lean`).

`estimateOfDensity` (priority 2000) answers whenever an exact density exists.
`massOfWeighted` (1800) answers a collapsed program against its prior's law.
`estimateJoint` and `estimateCollapsed` (1500) match disjoint literal shapes, a
returned pair and a returned first draw, and `estimateMarginal` (1000) is the
fallback for a bind. Each reconstruction law that integrates against the
reference jointly in the input asks the reference's s-finiteness as a kernel
(`SFiniteKernel`); the product reference of `estimateJoint` carries its
s-finiteness in its own spelling.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.EstimateBind

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space
open RePPL.Inference.Weighted.Estimate RePPL.Inference.Density.Densities.Joint RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx}

/-! ### Means of first-order kernels -/

section Means

variable {environment : FirstOrderContext context}

/-- A weight's extended value, measurable on the Church weights. -/
@[trust_claim] theorem weight_measurable :
    ENNRealMeasurable (FirstOrder.real .nonneg).space
      (fun weight : NNReal => ENNReal.finite weight) :=
  finite_weight_measurable (MeasurableMap.identity _)

/-- Integrating against a first-order bind's kernel integrates its body's
kernel at each first draw. -/
@[trust_claim] theorem lintegral_kernel_bind {first ty : Ty} {left right : Grade}
    {firstType : FirstOrder first} {result : FirstOrder ty} {firstCode : Code context left first}
    {body : Code (first :: context) right ty}
    (firstReading : FirstOrderInterpretation environment firstType firstCode)
    (bodyReading : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      body)
    (input : Env base context) {function : ty.denote base → ENNReal}
    (measurable : ENNRealMeasurable result.space function) :
    lintegral ((firstReading.bind bodyReading).kernel input) function =
      lintegral (firstReading.kernel input)
        (fun value => lintegral (bodyReading.kernel (value, input)) function) := by
  rw [FirstOrderInterpretation.kernel_bind firstReading bodyReading,
    Measure.lintegral_bind _ _ measurable]
  rfl

/-- Integrating against a first-order bind whose first kernel is a point mass
at `value` integrates its body's kernel at `value`. -/
@[trust_claim] theorem lintegral_kernel_point {first ty : Ty} {left right : Grade}
    {firstType : FirstOrder first} {result : FirstOrder ty} {firstCode : Code context left first}
    {body : Code (first :: context) right ty}
    (firstReading : FirstOrderInterpretation environment firstType firstCode)
    (bodyReading : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      body)
    {input : Env base context} {value : first.denote base}
    (law : firstReading.kernel input = Measure.dirac firstType.space value)
    (function : ty.denote base → ENNReal) :
    lintegral ((firstReading.bind bodyReading).kernel input) function =
      lintegral (bodyReading.kernel (value, input)) function :=
  congrArg (fun law => lintegral law function)
    (FirstOrderInterpretation.kernel_bind_point firstType _ firstReading bodyReading law)

/-- Integrating against a first-order kernel that is a point mass reads the
integrand there. -/
@[trust_claim] theorem lintegral_kernel_of_dirac {ty : Ty} {grade : Grade} {result : FirstOrder ty}
    {code : Code context grade ty} (reading : FirstOrderInterpretation environment result code)
    {input : Env base context} {value : ty.denote base}
    (law : reading.kernel input = Measure.dirac result.space value)
    {function : ty.denote base → ENNReal}
    (functionMeasurable : ENNRealMeasurable result.space function) :
    lintegral (reading.kernel input) function = function value := by
  rw [law]
  exact lintegral_dirac result.space _ functionMeasurable

/-- The return of a measurable pure value is first-order at its carriers. -/
@[trust_claim] theorem retFirstOrder {ty : Ty} {result : FirstOrder ty} {value : Val context ty}
    (evidence : ValueEvidence environment result value) :
    FirstOrderInterpretation environment result (.ret value) :=
  FirstOrderInterpretation.ret evidence.pure

end Means

/-! ### Joint draws (forward) -/

section Joint

variable {first second : Ty} {environment : FirstOrderContext context}

/-- The mean of the pair's estimate code, at any first-order reading of it and
of the coordinates' codes, is the second coordinate's mean at the pair times
the first's at the first coordinate: the second code runs without reading the
first's weight. -/
@[trust_claim] theorem jointDensity_kernel_mean {firstType : FirstOrder first}
    {secondType : FirstOrder second} {firstCode : Code (first :: context) .prob (.real .nonneg)}
    {secondCode : Code (second :: first :: context) .prob (.real .nonneg)}
    (reading : FirstOrderInterpretation
      (FirstOrderContext.cons (.product firstType secondType) environment) (.real .nonneg)
      (jointDensityCode firstCode secondCode))
    (firstReading : FirstOrderInterpretation (FirstOrderContext.cons firstType environment)
      (.real .nonneg) firstCode)
    (secondReading : FirstOrderInterpretation
      (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
      (.real .nonneg) secondCode)
    (point : first.denote base × second.denote base) (input : Env base context) :
    lintegral (reading.kernel (point, input)) (fun weight => ENNReal.finite weight) =
      ENNReal.mul
        (lintegral (secondReading.kernel (point.2, (point.1, input)))
          (fun weight => ENNReal.finite weight))
        (lintegral (firstReading.kernel (point.1, input))
          (fun weight => ENNReal.finite weight)) := by
  have firstAtValue : ValueEvidence
      (FirstOrderContext.cons (.product firstType secondType) environment) firstType
      (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := firstType) (rightType := secondType)
        (ValueMeasurable.var _ .head)⟩
  have firstAt := retFirstOrder firstAtValue
  have firstRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons firstType
        (FirstOrderContext.cons (.product firstType secondType) environment))
      (.real .nonneg)
      (firstCode.rename (Renaming.lift (Renaming.weaken (.product first second)))) :=
    firstReading.rename _ _
  have firstAgainValue : ValueEvidence
      (FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons firstType
          (FirstOrderContext.cons (.product firstType secondType) environment)))
      firstType (.var (.tail .head)) := ⟨_, ValueMeasurable.var _ (.tail .head)⟩
  have firstAgain := retFirstOrder firstAgainValue
  have secondAtValue : ValueEvidence
      (FirstOrderContext.cons firstType
        (FirstOrderContext.cons (.real .nonneg)
          (FirstOrderContext.cons firstType
            (FirstOrderContext.cons (.product firstType secondType) environment))))
      secondType (.snd (.var (.tail (.tail (.tail .head))))) :=
    ⟨_,
      ValueMeasurable.snd (leftType := firstType) (rightType := secondType)
        (ValueMeasurable.var _ (.tail (.tail (.tail .head))))⟩
  have secondAt := retFirstOrder secondAtValue
  have secondRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons secondType
        (FirstOrderContext.cons firstType
          (FirstOrderContext.cons (.real .nonneg)
            (FirstOrderContext.cons firstType
              (FirstOrderContext.cons (.product firstType secondType) environment)))))
      (.real .nonneg) (secondCode.rename (Renaming.lift (Renaming.lift beneathThree))) :=
    secondReading.rename _ _
  have productValue : ValueEvidence
      (FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons secondType
          (FirstOrderContext.cons firstType
            (FirstOrderContext.cons (.real .nonneg)
              (FirstOrderContext.cons firstType
                (FirstOrderContext.cons (.product firstType secondType) environment))))))
      (.real .nonneg)
      (.mul (d := .nonneg) (e := .nonneg) rfl (.var .head) (.var (.tail (.tail (.tail .head))))) :=
    ⟨_,
      ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl) (ValueMeasurable.var _ .head)
        (ValueMeasurable.var _ (.tail (.tail (.tail .head))))⟩
  have product := retFirstOrder productValue
  refine (lintegral_kernel_point firstAt
      (firstRenamed.bind (firstAgain.bind (secondAt.bind (secondRenamed.bind product))))
      (input := (point, input))
      (FirstOrderInterpretation.kernel_ret_eval firstAtValue.pure firstAt _) _).trans
    ?_
  refine (lintegral_kernel_bind firstRenamed
      (firstAgain.bind (secondAt.bind (secondRenamed.bind product))) _ weight_measurable).trans
    ?_
  refine (lintegral_congr
      (right := fun firstWeight =>
        ENNReal.mul (ENNReal.finite firstWeight)
          (lintegral (secondReading.kernel (point.2, (point.1, input)))
            (fun weight => ENNReal.finite weight)))
      _ fun firstWeight => ?_).trans
    ?_
  · refine (lintegral_kernel_point firstAgain (secondAt.bind (secondRenamed.bind product))
        (FirstOrderInterpretation.kernel_ret_eval firstAgainValue.pure firstAgain _) _).trans
      ?_
    refine (lintegral_kernel_point secondAt (secondRenamed.bind product)
        (FirstOrderInterpretation.kernel_ret_eval secondAtValue.pure secondAt _) _).trans
      ?_
    refine (lintegral_kernel_bind secondRenamed product _ weight_measurable).trans ?_
    refine (lintegral_congr _ fun secondWeight =>
        lintegral_kernel_of_dirac product
          (FirstOrderInterpretation.kernel_ret_eval productValue.pure product _)
          weight_measurable).trans
      ?_
    rw [FirstOrderInterpretation.kernel_rename_apply secondRenamed secondReading,
      Renaming.eval_lift, Renaming.eval_lift, beneathThree_eval]
    simp only [phrase_eval, Var.get]
    exact (lintegral_congr _ fun secondWeight =>
        (ENNReal.finite_mul_finite secondWeight firstWeight).symm.trans
          (ENNReal.mul_comm _ _)).trans
      (lintegral_smul _ _ weight_measurable)
  rw [FirstOrderInterpretation.kernel_rename_apply firstRenamed firstReading, Renaming.eval_lift,
    Renaming.eval_weaken]
  simp only [phrase_eval, Var.get]
  refine (lintegral_congr _ fun firstWeight => ENNReal.mul_comm _ _).trans ?_
  exact lintegral_smul _ _ weight_measurable

variable {left right : Grade} {firstProgram : Code context left first}
  {secondProgram : Code (first :: context) right second}
  {result : FirstOrder (.product first second)} {encoding : Encoding source environment}
  {firstReference : Measure result.product_left.space}
  {secondReference : Measure result.product_right.space}

/-- Product-density estimation rule (`DensityEstimate` against a product
reference `firstReference ⊗ secondReference`) for a sequential pair program
`x ← firstProgram; y ← secondProgram x; return (x, y)`: evaluates unbiased
density estimators for `firstProgram` at `x` and `secondProgram x` at `y`
independently and multiplies their outputs.

Requires `SFinite secondReference`, an unbiased `DensityEstimate firstProgram`
against `firstReference`, and an unbiased `DensityEstimate secondProgram`
against `secondReference` over every `x`, discharging unbiasedness of the
product for the joint semiproduct density.

Surface usage: selected automatically by `derive` on joint-pair
`DensityEstimate` goals, or invoked explicitly via `apply_rule estimateJoint`. -/
@[api rules, macro_inline, algorithm Core.Rules.Rank.qualifiedComposite, trust_claim] def estimateJoint
    {secondFinite : Measure.SFinite secondReference}
    (firstEstimate : ChurchDensityEstimateAnswer source environment result.product_left left
      firstProgram (Kernel.const source firstReference) encoding)
    (secondEstimate : ChurchDensityEstimateAnswer (Space.product source result.product_left.space)
      (FirstOrderContext.cons result.product_left environment) result.product_right right
      secondProgram (Kernel.const _ secondReference)
      (Encoding.extend result.product_left (inner := encoding))) :
    ChurchDensityEstimateAnswer source environment result (Grade.join left (Grade.join right .prob))
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head)))))
      (Kernel.const source (Measure.prod firstReference secondReference secondFinite))
      encoding where
  exhibit := jointDensityCode firstEstimate.exhibit secondEstimate.exhibit
  holds := by
    obtain ⟨firstMeaning, _, ⟨firstDensity, ⟨firstMeasurable, firstIsDensity⟩,
      firstUnbiased⟩, ⟨firstInner, rfl⟩⟩ := law_view firstEstimate
    obtain ⟨secondMeaning, _, ⟨secondDensity, ⟨secondMeasurable, secondIsDensity⟩,
      secondUnbiased⟩, ⟨secondInner, rfl⟩⟩ := law_view secondEstimate
    let pairEvidence : ValueEvidence
        (FirstOrderContext.cons result.product_right
          (FirstOrderContext.cons result.product_left environment))
        result (.pair (.var (.tail .head)) (.var .head)) :=
      ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)⟩
    let pairMeaning : FirstOrderInterpretation
        (FirstOrderContext.cons result.product_left environment) result
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head)))) :=
      secondMeaning.bind (FirstOrderInterpretation.ret pairEvidence.pure)
    let jointMeaning := firstMeaning.bind pairMeaning
    have fibersFinite : ∀ input : Env base context,
        Kernel.IsSFinite (secondMeaning.kernel.precomp (fun value => (value, input))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ environment.space input))) := fun _ =>
              secondMeaning.kernel_isSFinite.precomp _ _
    have jointLaw : ∀ input : Env base context,
        jointMeaning.kernel input =
          Measure.semiproduct (firstMeaning.kernel input)
            (secondMeaning.kernel.precomp (fun value => (value, input))
              (Space.pair_measurable (MeasurableMap.identity _)
                (MeasurableMap.constant _ environment.space input)))
            (fibersFinite input) := by
      intro input
      refine (FirstOrderInterpretation.kernel_bind firstMeaning pairMeaning input).trans ?_
      unfold Measure.semiproduct
      congr 1
      apply Kernel.ext
      intro value
      rw [Kernel.attach_apply, Kernel.precomp_apply]
      exact (FirstOrderInterpretation.kernel_bind_ret result.product_right pairEvidence.pure
          pairMeaning (FirstOrderInterpretation.ret pairEvidence.pure) (value, input)
          (MeasurableMap.comp pairEvidence.measurable
            (Space.pair_measurable (MeasurableMap.identity _)
              (MeasurableMap.constant _ _ (value, input))))).trans
        (Measure.map_congr_function _ _ _
          (funext fun point => by simp only [phrase_eval, Var.get] <;> rfl))
    let estimateMeaning := jointDensityInterpretation (environment := environment)
      (firstType := result.product_left) (secondType := result.product_right) firstInner secondInner
    apply law_view_of jointMeaning
    refine ⟨_,
      ⟨jointDensity firstDensity secondDensity,
        ⟨jointDensity_measurable firstMeasurable secondMeasurable, fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · have firstAt := firstIsDensity parameter
      rw [Kernel.precomp_apply] at firstAt
      rw [Kernel.precomp_apply, jointLaw, firstAt]
      exact Measure.semiproduct_withDensity_prod firstReference
        (Kernel.jointly_measurable_slice firstMeasurable parameter) secondReference secondFinite _ _
        (kernelDensity := fun pair => secondDensity (parameter, pair.1) pair.2)
        (secondMeasurable.comp (Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
            (Space.first_measurable _ _))
          (Space.second_measurable _ _)))
        (fun value => secondIsDensity (parameter, value))
    exact { probability := fun _ => (estimateMeaning.kernel_isProbability _)
            mean_eq := fun pair =>
              (jointDensity_kernel_mean (environment := environment)
                  (firstType := result.product_left) (secondType := result.product_right)
                  estimateMeaning firstInner secondInner pair.2 (encoding.encode pair.1)).trans
                (congr
                  (congrArg ENNReal.mul ((secondUnbiased.mean_eq ((pair.1, pair.2.1), pair.2.2))))
                  ((firstUnbiased.mean_eq (pair.1, pair.2.1)))) }

end Joint

/-! ### Collapsed draws (back) -/

section Collapsed

variable {ty blockTy : Ty} {environment : FirstOrderContext context}

/-- At the point: the prior's estimate, then the block's weighted draw, and
the estimate times the draw's weight. -/
def Code.collapsedEstimate (priorCode : Code (ty :: context) .prob (.real .nonneg))
    (blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))) :
    Code (ty :: context) .prob (.real .nonneg) :=
  ch% do
    let prior ← priorCode
    let block ← blockCode
    return prior * block.2

/-- `Code.collapsedEstimate` is first-order when the prior's estimate code and
the block's code are. Its return reads a pure value. -/
@[trust_claim] theorem collapsedEstimateFirstOrder {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {priorCode : Code (ty :: context) .prob (.real .nonneg)}
    {blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))}
    (priorReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) priorCode)
    (blockReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.product blockType (.real .nonneg)) blockCode) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.collapsedEstimate priorCode blockCode) :=
  priorReading.bind ((blockReading.rename _ _).bind (retFirstOrder ⟨_,
    ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
      (ValueMeasurable.var _ (.tail .head))
      (ValueMeasurable.snd (leftType := blockType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head))⟩))

/-- The mean of `Code.collapsedEstimate`, at any first-order reading of it, of
the prior's estimate code and of the block's code, is the prior estimate's mean
times the block's expected weight: the block's draw never reads the prior's
estimate. -/
@[trust_claim] theorem collapsedEstimate_kernel_mean {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {priorCode : Code (ty :: context) .prob (.real .nonneg)}
    {blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))}
    (reading : FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.collapsedEstimate priorCode blockCode))
    (priorReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) priorCode)
    (blockReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.product blockType (.real .nonneg)) blockCode)
    (point : ty.denote base) (input : Env base context) :
    lintegral (reading.kernel (point, input)) (fun weight => ENNReal.finite weight) =
      ENNReal.mul
        (lintegral (priorReading.kernel (point, input)) (fun weight => ENNReal.finite weight))
        (lintegral (blockReading.kernel (point, input)) drawWeight) := by
  have blockRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.product blockType (.real .nonneg)) (blockCode.rename (Renaming.weaken (.real .nonneg))) :=
    blockReading.rename _ _
  have weightedValue : ValueEvidence
      (FirstOrderContext.cons (.product blockType (.real .nonneg))
        (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment)))
      (.real .nonneg)
      (.mul (d := .nonneg) (e := .nonneg) rfl (.var (.tail .head)) (.snd (.var .head))) :=
    ⟨_,
      ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
        (ValueMeasurable.var _ (.tail .head))
        (ValueMeasurable.snd (leftType := blockType) (rightType := (.real .nonneg))
          (ValueMeasurable.var _ .head))⟩
  have weighted := retFirstOrder weightedValue
  refine (lintegral_kernel_bind priorReading (blockRenamed.bind weighted) _ weight_measurable).trans
    ?_
  refine (lintegral_congr
      (right := fun estimate =>
        ENNReal.mul (ENNReal.finite estimate)
          (lintegral (blockReading.kernel (point, input)) drawWeight))
      _ fun estimate => ?_).trans
    ?_
  · refine (lintegral_kernel_bind blockRenamed weighted _ weight_measurable).trans ?_
    refine (lintegral_congr _ fun draw =>
        lintegral_kernel_of_dirac weighted
          (FirstOrderInterpretation.kernel_ret_eval weightedValue.pure weighted _)
          weight_measurable).trans
      ?_
    rw [FirstOrderInterpretation.kernel_rename_apply blockRenamed blockReading,
      Renaming.eval_weaken]
    simp only [phrase_eval, Var.get]
    exact (lintegral_congr _ fun (draw : blockTy.denote base × NNReal) =>
        (ENNReal.finite_mul_finite estimate draw.2).symm).trans
      (lintegral_smul _ _ (finite_weight_measurable ((Space.second_measurable _ _))))
  refine (lintegral_congr _ fun estimate => ENNReal.mul_comm _ _).trans ?_
  refine (lintegral_smul _ _ weight_measurable).trans ?_
  exact ENNReal.mul_comm _ _

variable {priorGrade blockGrade : Grade} {result : FirstOrder ty} {blockType : FirstOrder blockTy}
  {prior : Code context priorGrade ty} {block : Code (ty :: context) blockGrade blockTy}
  {encoding : Encoding source environment}

/-- The block's mass at each drawn value, read from the block's own law at the
encoded parameters. -/
@[trust_claim] theorem kernelMass_measurable
    (blockMeaning : FirstOrderInterpretation (FirstOrderContext.cons result environment) blockType
      block) :
    ENNRealMeasurable (Space.product source result.space)
      (fun pair => blockMeaning.kernel (pair.2, encoding.encode pair.1) Set.univ) :=
  (blockMeaning.kernel.precomp (Encoding.extend result (inner := encoding)).encode
      (Encoding.extend result (inner := encoding)).measurable).measurable
    (Space.univ _)

/-- Stochastic collapsed-block density estimation rule (`DensityEstimate` for
`x ← prior; _ ← block x; return x`): multiplies an unbiased density estimate of
`prior` at `x` by the weight returned by a single properly weighted draw from
`block x` (whose mean is `block x`'s total mass).

Produces two subrequest obligations: `DensityEstimate prior reference` and
`WeightedSampler block` over every drawn value `x` (plus `FirstOrder blockTy`,
inferred automatically).

Surface usage: selected automatically by `derive` on collapsed `DensityEstimate`
goals (or applied via `apply_rule estimateCollapsed`). When the reference is
`law prior`, `massOfWeighted` fires first. -/
@[api rules, macro_inline, algorithm Core.Rules.Rank.qualifiedComposite, trust_claim] def estimateCollapsed
    {reference : Kernel source result.space}
    (priorEstimate : ChurchDensityEstimateAnswer source environment result priorGrade prior
      reference encoding)
    (blockSampler : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product source result.space) (FirstOrderContext.cons result environment)
      block (Encoding.extend result (inner := encoding)))
    (blockType : FirstOrder blockTy := by first | assumption | first_order) :
    ChurchDensityEstimateAnswer source environment result
      (Grade.join priorGrade (Grade.join blockGrade .prob))
      (.bind prior (.bind block (.ret (.var (.tail .head))))) reference encoding where
  exhibit := Code.collapsedEstimate priorEstimate.exhibit blockSampler.exhibit
  holds := by
    obtain ⟨priorMeaning, _, ⟨priorDensity, ⟨priorMeasurable, priorIsDensity⟩,
      priorUnbiased⟩, ⟨priorInner, rfl⟩⟩ := law_view priorEstimate
    obtain ⟨blockMeaning, _, blockProperlyWeighted, ⟨blockInner, rfl⟩⟩ :=
      Weighted.Law.view blockType blockSampler
    let estimateMeaning := collapsedEstimateFirstOrder (environment := environment)
      (result := result) (blockType := blockType) priorInner blockInner
    let collapsed : FirstOrderInterpretation environment result
        (Collapsed.Code.collapse prior block) :=
      priorMeaning.bind (blockMeaning.bind ⟨Meaning.Safe.ret (Meaning.Safe.var _)⟩)
    apply law_view_of collapsed
    refine ⟨_,
      ⟨fun parameter point =>
          ENNReal.mul (priorDensity parameter point)
            (blockMeaning.kernel (point, encoding.encode parameter) Set.univ),
        ⟨priorMeasurable.mul (kernelMass_measurable blockMeaning), fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · have priorAt := priorIsDensity parameter
      rw [Kernel.precomp_apply] at priorAt
      rw [Kernel.precomp_apply,
        Collapsed.kernel_collapse_apply result blockType collapsed priorMeaning blockMeaning,
        priorAt]
      have massMeasurable : ENNRealMeasurable result.space
          (fun point => blockMeaning.kernel (point, encoding.encode parameter) Set.univ) :=
        (blockMeaning.kernel.measurable (Space.univ _)).comp (Space.pair_measurable
          (MeasurableMap.identity result.space)
          (MeasurableMap.constant result.space environment.space (encoding.encode parameter)))
      exact Measure.withDensity_withDensity _
        (Kernel.jointly_measurable_slice priorMeasurable parameter) massMeasurable
    · exact { probability := fun _ => (estimateMeaning.kernel_isProbability _)
              mean_eq := fun pair =>
                (collapsedEstimate_kernel_mean (environment := environment) (result := result)
                    (blockType := blockType) estimateMeaning priorInner blockInner pair.2
                    (encoding.encode pair.1)).trans
                  (congr (congrArg ENNReal.mul ((priorUnbiased.mean_eq pair)))
                    (properlyWeighted_mass (blockProperlyWeighted pair))) }

/-- The block's weight, as the estimate read at the point. -/
def Code.blockWeight (blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))) :
    Code (ty :: context) .prob (.real .nonneg) :=
  ch% do
    let block ← blockCode
    return block.2

/-- The block's weight code is first-order when the block's code is. Its
return reads a pure value. -/
@[trust_claim] theorem blockWeightFirstOrder
    {blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))}
    (blockReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.product blockType (.real .nonneg)) blockCode) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.blockWeight blockCode) :=
  blockReading.bind (retFirstOrder ⟨_,
    ValueMeasurable.snd (leftType := blockType) (rightType := (.real .nonneg))
      (ValueMeasurable.var _ .head)⟩)

/-- The mean of the block's weight code, at any first-order reading of it and
of the block's code, is the block's expected weight. -/
@[trust_claim] theorem blockWeight_kernel_mean
    {blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))}
    (reading : FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.blockWeight blockCode))
    (blockReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.product blockType (.real .nonneg)) blockCode)
    (input : Env base (ty :: context)) :
    lintegral (reading.kernel input) (fun weight => ENNReal.finite weight) =
      lintegral (blockReading.kernel input) drawWeight := by
  have weightEvidence : ValueEvidence
      (FirstOrderContext.cons (.product blockType (.real .nonneg))
        (FirstOrderContext.cons result environment))
      (.real .nonneg) (.snd (.var .head)) :=
    ⟨_,
      ValueMeasurable.snd (leftType := blockType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  have weight := retFirstOrder weightEvidence
  refine (lintegral_kernel_bind blockReading weight input weight_measurable).trans ?_
  exact lintegral_congr _ fun draw =>
    (lintegral_kernel_of_dirac weight
        (FirstOrderInterpretation.kernel_ret_eval weightEvidence.pure weight _)
        weight_measurable).trans
      (by simp only [phrase_eval, Var.get] <;> rfl)

/-- Own-law collapsed density estimation rule (`DensityEstimate` of
`x ← prior; _ ← block x; return x` against `law prior`): because `prior`'s
density against its own law is identically `1`, runs a properly weighted
sampler for `block x` and returns its weight alone as an unbiased density
estimate of the collapsed model against `prior`.

Requires a safe `FirstOrderInterpretation` of `prior`, a `WeightedSampler block`
answer over every `x`, and `FirstOrder blockTy` (inferred automatically).

Surface usage: selected automatically by `derive` ahead of `estimateCollapsed`
when `importance` asks for `DensityEstimate model (law prior)` on a collapsed
model, or applied via `apply_rule massOfWeighted`. -/
@[api rules, macro_inline, conversion Core.Rules.Rank.qualifiedOwnLaw, trust_claim] def massOfWeighted
    (meaning : FirstOrderInterpretation environment result prior)
    (blockSampler : Weighted.Answer.Encoded.WeightedSamplerAnswer
      (Space.product source result.space) (FirstOrderContext.cons result environment)
      block (Encoding.extend result (inner := encoding)))
    (blockType : FirstOrder blockTy := by first | assumption | first_order) :
    ChurchDensityEstimateAnswer source environment result
      (Grade.join priorGrade (Grade.join blockGrade .prob))
      (.bind prior (.bind block (.ret (.var (.tail .head))))) (encoding.read meaning.kernel)
      encoding where
  exhibit := Code.blockWeight blockSampler.exhibit
  holds := by
    obtain ⟨blockMeaning, _, blockProperlyWeighted, ⟨blockInner, rfl⟩⟩ :=
      Weighted.Law.view blockType blockSampler
    let weightMeaning := blockWeightFirstOrder (environment := environment) (result := result)
      (blockType := blockType) blockInner
    let collapsed : FirstOrderInterpretation environment result
        (Collapsed.Code.collapse prior block) :=
      meaning.bind (blockMeaning.bind ⟨Meaning.Safe.ret (Meaning.Safe.var _)⟩)
    apply law_view_of collapsed
    refine ⟨_,
      ⟨fun parameter point => blockMeaning.kernel (point, encoding.encode parameter) Set.univ,
        ⟨kernelMass_measurable blockMeaning, fun parameter => ?_⟩, ?_⟩,
      ⟨weightMeaning, rfl⟩⟩
    · rw [Kernel.precomp_apply,
        Collapsed.kernel_collapse_apply result blockType collapsed meaning blockMeaning]
      rfl
    · refine { probability := fun _ => (weightMeaning.kernel_isProbability _)
               mean_eq := fun pair => ?_ }
      refine (blockWeight_kernel_mean (environment := environment) (result := result)
          (blockType := blockType) weightMeaning blockInner _).trans
        ?_
      exact properlyWeighted_mass (blockProperlyWeighted pair)

end Collapsed

/-! ### Marginals (down) -/

section Marginal

variable {first ty : Ty} {environment : FirstOrderContext context}

/-- At the point `y`: draw `(x, w)` from the sampler, read the continuation's
estimate at `y` above `x`, and return `w` times it. -/
def Code.marginalEstimate (sampler : Code context .prob (.product first (.real .nonneg)))
    (estimate : Code (ty :: first :: context) .prob (.real .nonneg)) :
    Code (ty :: context) .prob (.real .nonneg) :=
  let continued := estimate.rename (Renaming.lift
    (Renaming.lift (Renaming.skip (.product first (.real .nonneg)) (Renaming.weaken ty))))
  ch% point ⊢ do
    let sampled ← sampler
    let latent := sampled.1
    let observed := point
    let weight ← continued
    return sampled.2 * weight

/-- `Code.marginalEstimate` is first-order when the sampler's code and the
continuation's estimate code are. Its returns read pure values. -/
@[trust_claim] theorem marginalEstimateFirstOrder {firstType : FirstOrder first}
    {result : FirstOrder ty} {samplerCode : Code context .prob (.product first (.real .nonneg))}
    {estimateCode : Code (ty :: first :: context) .prob (.real .nonneg)}
    (samplerReading : FirstOrderInterpretation environment (.product firstType (.real .nonneg))
      samplerCode)
    (estimateReading : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons firstType environment)) (.real .nonneg)
      estimateCode) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.marginalEstimate samplerCode estimateCode) :=
  (samplerReading.rename _ _).bind (FirstOrderInterpretation.bind (a := firstType)
    (retFirstOrder ⟨_,
      ValueMeasurable.fst (leftType := firstType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩)
    (FirstOrderInterpretation.bind (a := result)
      (retFirstOrder ⟨_, ValueMeasurable.var _ (.tail (.tail .head))⟩)
      ((estimateReading.rename _ _).bind (retFirstOrder ⟨_,
        ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
          (ValueMeasurable.snd (leftType := firstType) (rightType := (.real .nonneg))
            (ValueMeasurable.var _ (.tail (.tail (.tail .head)))))
          (ValueMeasurable.var _ .head)⟩))))

/-- The mean of `Code.marginalEstimate` at `y`, at any first-order reading of
it, of the sampler's code and of the continuation's estimate code, is the
sampler's weighted mean of the continuation estimate's mean at `y` above each
drawn value. -/
@[trust_claim] theorem marginalEstimate_kernel_mean {firstType : FirstOrder first}
    {result : FirstOrder ty} {samplerCode : Code context .prob (.product first (.real .nonneg))}
    {estimateCode : Code (ty :: first :: context) .prob (.real .nonneg)}
    (reading : FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.marginalEstimate samplerCode estimateCode))
    (samplerReading : FirstOrderInterpretation environment (.product firstType (.real .nonneg))
      samplerCode)
    (estimateReading : FirstOrderInterpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons firstType environment)) (.real .nonneg)
      estimateCode)
    (point : ty.denote base) (input : Env base context) :
    lintegral (reading.kernel (point, input)) (fun weight => ENNReal.finite weight) =
      lintegral (samplerReading.kernel input) (fun draw =>
        ENNReal.mul (drawWeight draw)
          (lintegral (estimateReading.kernel (point, (draw.1, input)))
            (fun weight => ENNReal.finite weight))) := by
  have samplerRenamed : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.product firstType (.real .nonneg)) (samplerCode.rename (Renaming.weaken ty)) :=
    samplerReading.rename _ _
  have firstAtValue : ValueEvidence
      (FirstOrderContext.cons (.product firstType (.real .nonneg))
        (FirstOrderContext.cons result environment))
      firstType (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := firstType) (rightType := (.real .nonneg))
        (ValueMeasurable.var _ .head)⟩
  have firstAt := retFirstOrder firstAtValue
  have pointAtValue : ValueEvidence
      (FirstOrderContext.cons firstType
        (FirstOrderContext.cons (.product firstType (.real .nonneg))
          (FirstOrderContext.cons result environment)))
      result (.var (.tail (.tail .head))) := ⟨_, ValueMeasurable.var _ (.tail (.tail .head))⟩
  have pointAt := retFirstOrder pointAtValue
  have estimateRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons result
        (FirstOrderContext.cons firstType
          (FirstOrderContext.cons (.product firstType (.real .nonneg))
            (FirstOrderContext.cons result environment))))
      (.real .nonneg)
      (estimateCode.rename (Renaming.lift
        (Renaming.lift (Renaming.skip (.product first (.real .nonneg)) (Renaming.weaken ty))))) :=
    estimateReading.rename _ _
  have productValue : ValueEvidence
      (FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons result
          (FirstOrderContext.cons firstType
            (FirstOrderContext.cons (.product firstType (.real .nonneg))
              (FirstOrderContext.cons result environment)))))
      (.real .nonneg)
      (.mul (d := .nonneg) (e := .nonneg) rfl (.snd (.var (.tail (.tail (.tail .head)))))
        (.var .head)) :=
    ⟨_,
      ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
        (ValueMeasurable.snd (leftType := firstType) (rightType := (.real .nonneg))
          (ValueMeasurable.var _ (.tail (.tail (.tail .head)))))
        (ValueMeasurable.var _ .head)⟩
  have product := retFirstOrder productValue
  refine (lintegral_kernel_bind samplerRenamed
      (firstAt.bind (pointAt.bind (estimateRenamed.bind product))) _ weight_measurable).trans
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply samplerRenamed samplerReading,
    Renaming.eval_weaken]
  refine lintegral_congr _ fun draw => ?_
  refine (lintegral_kernel_point firstAt (pointAt.bind (estimateRenamed.bind product))
      (FirstOrderInterpretation.kernel_ret_eval firstAtValue.pure firstAt _) _).trans
    ?_
  refine (lintegral_kernel_point pointAt (estimateRenamed.bind product)
      (FirstOrderInterpretation.kernel_ret_eval pointAtValue.pure pointAt _) _).trans
    ?_
  refine (lintegral_kernel_bind estimateRenamed product _ weight_measurable).trans ?_
  refine (lintegral_congr _ fun estimate =>
      lintegral_kernel_of_dirac product
        (FirstOrderInterpretation.kernel_ret_eval productValue.pure product _)
        weight_measurable).trans
    ?_
  rw [FirstOrderInterpretation.kernel_rename_apply estimateRenamed estimateReading,
    Renaming.eval_lift, Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_weaken]
  simp only [phrase_eval, Var.get]
  exact (lintegral_congr _ fun estimate => (ENNReal.finite_mul_finite draw.2 estimate).symm).trans
    (lintegral_smul _ _ weight_measurable)

variable {firstGrade continuationGrade : Grade} {firstType : FirstOrder first}
  {result : FirstOrder ty} {firstProgram : Code context firstGrade first}
  {continuation : Code (first :: context) continuationGrade ty}
  {encoding : Encoding source environment}

/-- Monte Carlo marginal-density estimation rule (`DensityEstimate (Code.bind firstProgram continuation) reference`):
draws a weighted latent `(x, w)` from `WeightedSampler firstProgram`, evaluates
an unbiased `DensityEstimate continuation` at `(x, y)`, and returns `w · e`,
whose expectation integrates out `x` to recover the marginal density at `y`.

Requires `WeightedSampler firstProgram`, `DensityEstimate continuation` at the
pulled-back reference over every `x`, and `[SFiniteKernel reference]`
(discharged by typeclass search for stock references).

Surface usage: selected automatically by `derive` on marginal `DensityEstimate`
goals when exact prefix integration is unavailable, or invoked via
`apply_rule estimateMarginal`. -/
@[api rules, macro_inline, algorithm Core.Rules.Rank.qualifiedGeneral, trust_claim] def estimateMarginal
    {reference : Kernel source result.space}
    (sampler : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment
      firstProgram encoding)
    (estimate : ChurchDensityEstimateAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) result continuationGrade continuation
      (reference.precomp Prod.fst (Space.first_measurable source firstType.space))
      (Encoding.extend firstType (inner := encoding)))
    [referenceFinite : Weighted.Answer.SFiniteKernel reference] :
    ChurchDensityEstimateAnswer source environment result (Grade.join firstGrade continuationGrade)
      (.bind firstProgram continuation) reference encoding where
  exhibit := Code.marginalEstimate sampler.exhibit estimate.exhibit
  holds := by
    obtain ⟨firstMeaning, _, samplerProperlyWeighted, ⟨samplerInner, rfl⟩⟩ :=
      Weighted.Law.view firstType sampler
    obtain ⟨continuationMeaning, _, ⟨continuationDensity,
      ⟨continuationMeasurable, continuationIsDensity⟩, continuationUnbiased⟩,
      ⟨estimateInner, rfl⟩⟩ := law_view estimate
    let firstLaw := firstMeaning.kernel.precomp encoding.encode encoding.measurable
    let firstFinite : Kernel.IsSFinite firstLaw :=
      firstMeaning.kernel_isSFinite.precomp encoding.encode encoding.measurable
    let continuationLaw := continuationMeaning.kernel.precomp
      (Encoding.extend firstType (inner := encoding)).encode
      (Encoding.extend firstType (inner := encoding)).measurable
    let marginal := Kernel.densityBind firstLaw firstFinite continuationLaw reference
      referenceFinite.sfinite continuationDensity continuationMeasurable
      (fun input => Measure.ae_of_forall fun value => continuationIsDensity (input, value))
    have bindLaw : ∀ parameter,
        (firstMeaning.bind continuationMeaning).kernel (encoding.encode parameter) =
          ((firstLaw.attach firstFinite).comp continuationLaw) parameter := by
      intro parameter
      apply Measure.ext
      intro set measurable
      rw [Kernel.comp_apply_measurable _ _ _ measurable, Kernel.attach_apply,
        lintegral_map _ _ _ (continuationLaw.measurable measurable),
        FirstOrderInterpretation.kernel_bind firstMeaning continuationMeaning,
        Measure.bind_apply _ _ measurable]
      rfl
    let estimateMeaning := marginalEstimateFirstOrder (environment := environment)
      (firstType := firstType) (result := result) samplerInner estimateInner
    apply law_view_of (firstMeaning.bind continuationMeaning)
    refine ⟨_, ⟨marginal.density, ⟨marginal.density_measurable, fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · rw [Kernel.precomp_apply, bindLaw]
      exact marginal.reconstruct parameter
    · refine { probability := fun _ => (estimateMeaning.kernel_isProbability _)
               mean_eq := fun pair => ?_ }
      have slice : ENNRealMeasurable firstType.space
          (fun value => continuationDensity (pair.1, value) pair.2) :=
        continuationMeasurable.comp (Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.constant _ _ pair.1) (MeasurableMap.identity _))
          (MeasurableMap.constant _ _ pair.2))
      refine (marginalEstimate_kernel_mean (environment := environment) (firstType := firstType)
          (result := result) estimateMeaning samplerInner estimateInner pair.2
          (encoding.encode pair.1)).trans
        ?_
      refine (lintegral_congr _ fun draw =>
          congrArg (ENNReal.mul (drawWeight draw))
            ((continuationUnbiased.mean_eq ((pair.1, draw.1), pair.2)))).trans
        ?_
      exact (((samplerProperlyWeighted pair.1).lintegral slice)).trans
        (Kernel.densityBind_density _ _ _ _ _ _ _ _ _ _).symm

end Marginal

/-! ### A change of reference -/

section Chain

variable {ty : Ty} {environment : FirstOrderContext context}

/-- At the point: two estimates, independent given the point, and their
product. -/
def Code.productEstimate (left right : Code (ty :: context) .prob (.real .nonneg)) :
    Code (ty :: context) .prob (.real .nonneg) :=
  ch% do
    let first ← left
    let second ← right
    return first * second

/-- `Code.productEstimate` is first-order when its two estimate codes are. Its
return reads a pure value. -/
@[trust_claim] theorem productEstimateFirstOrder {result : FirstOrder ty}
    {leftCode rightCode : Code (ty :: context) .prob (.real .nonneg)}
    (leftReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) leftCode)
    (rightReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) rightCode) :
    FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.productEstimate leftCode rightCode) :=
  leftReading.bind ((rightReading.rename _ _).bind (retFirstOrder ⟨_,
    ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
      (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩))

/-- The mean of `Code.productEstimate`, at any first-order reading of it and of
its two estimate codes, is the product of the two means. -/
@[trust_claim] theorem productEstimate_kernel_mean {result : FirstOrder ty}
    {leftCode rightCode : Code (ty :: context) .prob (.real .nonneg)}
    (reading : FirstOrderInterpretation (FirstOrderContext.cons result environment) (.real .nonneg)
      (Code.productEstimate leftCode rightCode))
    (leftReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) leftCode)
    (rightReading : FirstOrderInterpretation (FirstOrderContext.cons result environment)
      (.real .nonneg) rightCode)
    (point : ty.denote base) (input : Env base context) :
    lintegral (reading.kernel (point, input)) (fun weight => ENNReal.finite weight) =
      ENNReal.mul
        (lintegral (leftReading.kernel (point, input)) (fun weight => ENNReal.finite weight))
        (lintegral (rightReading.kernel (point, input)) (fun weight => ENNReal.finite weight)) := by
  have rightRenamed : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment))
      (.real .nonneg) (rightCode.rename (Renaming.weaken (.real .nonneg))) :=
    rightReading.rename _ _
  have productValue : ValueEvidence
      (FirstOrderContext.cons (.real .nonneg)
        (FirstOrderContext.cons (.real .nonneg) (FirstOrderContext.cons result environment)))
      (.real .nonneg) (.mul (d := .nonneg) (e := .nonneg) rfl (.var (.tail .head)) (.var .head)) :=
    ⟨_,
      ValueMeasurable.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
        (ValueMeasurable.var _ (.tail .head)) (ValueMeasurable.var _ .head)⟩
  have product := retFirstOrder productValue
  refine (lintegral_kernel_bind leftReading (rightRenamed.bind product) _ weight_measurable).trans
    ?_
  refine (lintegral_congr
      (right := fun left =>
        ENNReal.mul (ENNReal.finite left)
          (lintegral (rightReading.kernel (point, input)) (fun weight => ENNReal.finite weight)))
      _ fun left => ?_).trans
    ?_
  · refine (lintegral_kernel_bind rightRenamed product _ weight_measurable).trans ?_
    refine (lintegral_congr _ fun right =>
        lintegral_kernel_of_dirac product
          (FirstOrderInterpretation.kernel_ret_eval productValue.pure product _)
          weight_measurable).trans
      ?_
    rw [FirstOrderInterpretation.kernel_rename_apply rightRenamed rightReading,
      Renaming.eval_weaken]
    simp only [phrase_eval, Var.get]
    exact (lintegral_congr _ fun right => (ENNReal.finite_mul_finite left right).symm).trans
      (lintegral_smul _ _ weight_measurable)
  refine (lintegral_congr _ fun left => ENNReal.mul_comm _ _).trans ?_
  refine (lintegral_smul _ _ weight_measurable).trans ?_
  exact ENNReal.mul_comm _ _

variable {outerGrade innerGrade : Grade} {result : FirstOrder ty}
  {outer : Code context outerGrade ty} {inner : Code context innerGrade ty}
  {encoding : Encoding source environment}

/-- `estimateChain`: the change of reference through an intermediate program
`N`. An estimate of `N`'s density against the reference times an estimate of
`M`'s density against `N`'s law, drawn independently at the same point, is an
estimate of `M`'s density against the reference: the means multiply
(`productEstimate_kernel_mean`), and so do the densities
(`Measure.withDensity_withDensity`). No goal determines `N`, so it is not
registered. -/
@[macro_inline, trust_claim] def estimateChain {reference : Kernel source result.space}
    (meaning : FirstOrderInterpretation environment result inner)
    (innerEstimate : ChurchDensityEstimateAnswer source environment result innerGrade inner
      reference encoding)
    (outerEstimate : ChurchDensityEstimateAnswer source environment result outerGrade outer
      (encoding.read meaning.kernel) encoding) :
    ChurchDensityEstimateAnswer source environment result outerGrade outer reference encoding where
  exhibit := Code.productEstimate innerEstimate.exhibit outerEstimate.exhibit
  holds := by
    let innerMeaning := meaning
    obtain ⟨_, _, ⟨innerDensity, ⟨innerMeasurable, innerIsDensity⟩,
      innerUnbiased⟩, ⟨innerEstimateMeaning, rfl⟩⟩ := law_view innerEstimate
    obtain ⟨outerMeaning, _, ⟨outerDensity, ⟨outerMeasurable, outerIsDensity⟩,
      outerUnbiased⟩, ⟨outerEstimateMeaning, rfl⟩⟩ := law_view outerEstimate
    let estimateMeaning := productEstimateFirstOrder (environment := environment) (result := result)
      innerEstimateMeaning outerEstimateMeaning
    apply law_view_of outerMeaning
    refine ⟨_,
      ⟨fun parameter point =>
          ENNReal.mul (innerDensity parameter point) (outerDensity parameter point),
        ⟨innerMeasurable.mul outerMeasurable, fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · have innerAt := innerIsDensity parameter
      have outerAt := outerIsDensity parameter
      change innerMeaning.kernel (encoding.encode parameter) =
        (reference parameter).withDensity (innerDensity parameter) at innerAt
      change outerMeaning.kernel (encoding.encode parameter) =
        (meaning.kernel (encoding.encode parameter)).withDensity (outerDensity parameter)
        at outerAt
      rw [innerAt] at outerAt
      exact outerAt.trans (Measure.withDensity_withDensity _
        (Kernel.jointly_measurable_slice innerMeasurable parameter)
        (Kernel.jointly_measurable_slice outerMeasurable parameter))
    · exact { probability := fun _ => (estimateMeaning.kernel_isProbability _)
              mean_eq := fun pair =>
                (productEstimate_kernel_mean (environment := environment) (result := result)
                    estimateMeaning innerEstimateMeaning outerEstimateMeaning pair.2
                    (encoding.encode pair.1)).trans
                  (congr (congrArg ENNReal.mul ((innerUnbiased.mean_eq pair)))
                    ((outerUnbiased.mean_eq pair))) }

end Chain

/-! ### Lifted programs -/

section Lift

variable {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- Grade-lifting rule for density estimators (`DensityEstimate (.lift program) reference`):
reuses an unbiased `DensityEstimate` of a `Prob` program `program` unchanged as
a `DensityEstimate` of `.lift program` (grade `Measure`), because lifting
preserves the underlying law identically.

Takes one `DensityEstimate program reference` premise and adds no new
obligations.

Surface usage: applied automatically by `derive` whenever a `Measure` model
contains a lifted `Prob` subprogram, or invoked via `apply_rule estimateOfLift`. -/
@[api rules, macro_inline, algorithm Core.Rules.Rank.qualifiedGeneral, trust_claim] def estimateOfLift
    {program : context ⊢ Prob ty} {reference : Kernel source result.space}
    (estimate : ChurchDensityEstimateAnswer source environment result .prob program reference
      encoding) :
    ChurchDensityEstimateAnswer source environment result .sfin (.lift program) reference
      encoding where
  exhibit := estimate.exhibit
  holds :=
    ⟨estimate.target, estimate.witness, Core.Law.lawDenotation_lift estimate.denotation,
      estimate.satisfaction, estimate.realization⟩

end Lift

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- Grade-lifting rule for law-level density estimators at arbitrary QBS
encoding and result type. -/
@[macro_inline, algorithm Core.Rules.Rank.qualifiedGeneral, trust_claim] def estimateOfLiftAt {X : Core.Law.QSpace} {ty : Ty}
    {encode : Hom X (environment context)} {program : context ⊢ Prob ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (estimate : Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) program) :
    Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) (.lift program) where
  exhibit := estimate.exhibit
  holds :=
    ⟨estimate.target, estimate.witness, Core.Law.lawDenotation_lift estimate.denotation,
      estimate.satisfaction, estimate.realization⟩

/-- Change of reference for law-level density estimates at arbitrary QBS
encoding and result type. -/
@[macro_inline, trust_claim] def estimateChainAt {X : Core.Law.QSpace} {ty : Ty}
    {outerGrade innerGrade : Grade} {encode : Hom X (environment context)}
    {outer : Code context outerGrade ty} {inner : Code context innerGrade ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (innerSafe : Safe inner Measure.Set.univ)
    (innerEstimate : Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) inner)
    (outerEstimate : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode ty fun x =>
        Laws.embed innerGrade (space ty) (meaning inner innerSafe (encode x)))
      outer) :
    Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference) outer where
  exhibit := Code.productEstimate innerEstimate.exhibit outerEstimate.exhibit
  holds := by
    obtain ⟨innerTarget, innerEst, innerDen, ⟨innerDens, innerSat, innerUnbiased⟩,
      innerCodeSafe, innerCodeReal⟩ := innerEstimate.holds
    obtain ⟨outerTarget, outerEst, outerDen, ⟨outerDens, outerSat, outerUnbiased⟩,
      outerCodeSafe, outerCodeReal⟩ := outerEstimate.holds
    let innerW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := innerDens
    let outerW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := outerDens
    have hInnerDen : innerTarget = Hom.comp (Laws.embed innerGrade (space ty)) (meaning inner innerSafe) :=
      (Core.Law.churchLawSubject context innerGrade ty).functional innerDen
        (Core.Law.lawDenotation inner innerSafe)
    let rightWeak := outerEstimate.exhibit.rename (Renaming.weaken (.real .nonneg))
    let rightWeakSafe : Safe rightWeak Measure.Set.univ :=
      Safe.rename outerEstimate.exhibit (Renaming.weaken (.real .nonneg)) outerCodeSafe
    let prodVal : Val (.real .nonneg :: .real .nonneg :: ty :: context) (.real .nonneg) :=
      .mul (d := .nonneg) (e := .nonneg) rfl (.var (.tail .head)) (.var .head)
    let prodValSafe : Safe prodVal Measure.Set.univ :=
      Safe.binary (.mul rfl) (Safe.var (.tail .head)) (Safe.var .head)
    let innerStepSafe : Safe (.bind rightWeak (.ret prodVal)) Measure.Set.univ :=
      Safe.bind rightWeakSafe (Safe.ret prodValSafe)
    let codeSafe : Safe (Code.productEstimate innerEstimate.exhibit outerEstimate.exhibit) Measure.Set.univ :=
      Safe.bind innerCodeSafe innerStepSafe
    let estHom : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (Code.productEstimate innerEstimate.exhibit outerEstimate.exhibit) codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (QuasiBorel.Space.pair innerW outerW)
    refine ⟨outerTarget, estHom, outerDen, ⟨witness, fun x => ?_, fun x value => ?_⟩,
      codeSafe, fun _ _ => rfl⟩
    · have hInnerAt : Laws.embed innerGrade (space ty) (meaning inner innerSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight innerW x) (reference x) :=
        (congrArg (fun f => f (encode x)) hInnerDen).symm.trans (innerSat x)
      have hOuter : outerTarget (encode x) =
          SFinite.weight (Density.Law.sectionWeight outerW x)
            (Laws.embed innerGrade (space ty) (meaning inner innerSafe (encode x))) :=
        outerSat x
      rw [hOuter, hInnerAt, SFinite.weight_weight]
      rfl
    · have hFinMeas : ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
        SFinite.weight_measurable finiteWeight
      change Measure.lintegral
          (Laws.embed .prob (space (.real .nonneg))
            (meaning (Code.productEstimate innerEstimate.exhibit outerEstimate.exhibit) codeSafe
              (value, encode x))).val ENNReal.finite =
        ENNReal.mul (innerW (value, x)) (outerW (value, x))
      unfold Code.productEstimate
      erw [bind_embed_everywhere innerEstimate.exhibit _ codeSafe innerCodeSafe innerStepSafe
          (value, encode x),
        SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
      have hInnerStep : ∀ w1 : NNReal,
          Measure.lintegral
              (Laws.embed .prob (space (.real .nonneg))
                (meaning (.bind rightWeak (.ret prodVal)) innerStepSafe (w1, value, encode x))).val
              ENNReal.finite =
            ENNReal.mul (ENNReal.finite w1) (outerW (value, x)) := by
        intro w1
        erw [bind_embed_everywhere rightWeak (.ret prodVal) innerStepSafe rightWeakSafe
            (Safe.ret prodValSafe) (w1, value, encode x),
          SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
        have hRightWeak : meaning rightWeak rightWeakSafe (w1, value, encode x) =
            meaning outerEstimate.exhibit outerCodeSafe (value, encode x) :=
          Safe.Meaning.weaken (bound := .real .nonneg) outerEstimate.exhibit outerCodeSafe
            rightWeakSafe w1 (value, encode x)
        rw [hRightWeak]
        have hRet : ∀ w2 : NNReal,
            Measure.lintegral
                (Laws.embed .prob (space (.real .nonneg))
                  (meaning (.ret prodVal) (Safe.ret prodValSafe) (w2, w1, value, encode x))).val
                ENNReal.finite =
              ENNReal.mul (ENNReal.finite w1) (ENNReal.finite w2) := by
          intro w2
          rw [Safe.Rules.ret_everywhere_of prodVal (Safe.ret prodValSafe) prodValSafe
              (w2, w1, value, encode x),
            Safe.Values.binary_apply _ _ _ prodValSafe (Safe.var (.tail .head)) (Safe.var .head),
            Safe.Values.var_apply (context := .real .nonneg :: .real .nonneg :: ty :: context)
              (.tail .head) (Safe.var (.tail .head)) (w2, w1, value, encode x),
            Safe.Values.var_apply (context := .real .nonneg :: .real .nonneg :: ty :: context)
              .head (Safe.var .head) (w2, w1, value, encode x),
            Ch.Meaning.Space.Laws.embed_unit]
          change Measure.lintegral (Measure.dirac _ (NNReal.mul w1 w2)) ENNReal.finite = _
          exact (Measure.lintegral_dirac _ _ hFinMeas).trans (ENNReal.finite_mul_finite w1 w2).symm
        refine (Measure.lintegral_congr _ hRet).trans ?_
        erw [Measure.lintegral_smul _ _ hFinMeas]
        exact congrArg (ENNReal.mul (ENNReal.finite w1))
          ((congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
              Measure.lintegral p.val.val ENNReal.finite) (outerCodeReal x value)).trans
            (outerUnbiased x value))
      refine (Measure.lintegral_congr _ hInnerStep).trans ?_
      refine (Measure.lintegral_congr _ fun w1 => ENNReal.mul_comm _ _).trans ?_
      erw [Measure.lintegral_smul _ _ hFinMeas, ENNReal.mul_comm]
      exact congrArg (fun m => ENNReal.mul m (outerW (value, x)))
        ((congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
            Measure.lintegral p.val.val ENNReal.finite) (innerCodeReal x value)).trans
          (innerUnbiased x value))

private theorem blockWeight_mean_at {ty blockTy : Ty}
    {blockCode : Code (ty :: context) .prob (.product blockTy (.real .nonneg))}
    (blockSafe : Safe blockCode Measure.Set.univ)
    (weightSafe : Safe (Code.blockWeight blockCode) Measure.Set.univ)
    (input : (environment (ty :: context)).Carrier) :
    Measure.lintegral (meaning (Code.blockWeight blockCode) weightSafe input).val.val ENNReal.finite =
      SFinite.mass (space blockTy)
        (SFinite.bind
          (Laws.embed .prob (space (.product blockTy (.real .nonneg)))
            (meaning blockCode blockSafe input))
          (SFinite.weightedLane (space blockTy))) := by
  have hFinMeas : ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
    SFinite.weight_measurable finiteWeight
  let sndSafe : Safe (.projectSecond (.var .head) :
      Val (.product blockTy (.real .nonneg) :: ty :: context) (.real .nonneg)) Measure.Set.univ :=
    Safe.projectSecond (Safe.var .head)
  change Measure.lintegral
      (Laws.embed .prob (space (.real .nonneg))
        (meaning (Code.blockWeight blockCode) weightSafe input)).val ENNReal.finite = _
  unfold Code.blockWeight
  erw [bind_embed_everywhere blockCode (.ret (.projectSecond (.var .head))) weightSafe blockSafe
      (Safe.ret sndSafe) input,
    SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas, SFinite.mass_bind]
  refine Measure.lintegral_congr _ fun draw => ?_
  change Measure.lintegral
      (Laws.embed .prob (space (.real .nonneg))
        (meaning (.ret (.projectSecond (.var .head))) (Safe.ret sndSafe) (draw, input))).val
      ENNReal.finite =
    SFinite.mass (space blockTy) (SFinite.weightedLane (space blockTy) draw)
  rw [Safe.Rules.ret_everywhere_of _ (Safe.ret sndSafe) sndSafe (draw, input),
    Safe.Rules.projectSecond_apply _ sndSafe (Safe.var .head),
    Safe.Values.var_apply (context := .product blockTy (.real .nonneg) :: ty :: context)
      .head (Safe.var .head) (draw, input),
    Ch.Meaning.Space.Laws.embed_unit]
  change Measure.lintegral (Measure.dirac _ draw.2) ENNReal.finite =
    SFinite.mass (space blockTy) (SFinite.scale (space blockTy) (ENNReal.finite draw.2, SFinite.pure (space blockTy) draw.1))
  rw [Measure.lintegral_dirac _ _ hFinMeas, SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one]

/-- Own-law collapsed density estimation at arbitrary QBS encoding, result type,
and block type (zero `FirstOrder` premises). -/
@[macro_inline, trust_claim] def massOfWeightedAt {X : Core.Law.QSpace} {ty blockTy : Ty}
    {priorGrade blockGrade : Grade} {encode : Hom X (environment context)}
    {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (priorSafe : Safe prior Measure.Set.univ)
    (blockSampler : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode) blockTy)
      block) :
    Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode ty fun x =>
        Laws.embed priorGrade (space ty) (meaning prior priorSafe (encode x)))
      (.bind prior (.bind block (.ret (.var (.tail .head))))) where
  exhibit := Code.blockWeight blockSampler.exhibit
  holds := by
    obtain ⟨blockTarget, samplerWitness, ⟨blockSafe, hBlockDen⟩, samplerSat,
      samplerSafe, samplerReal⟩ := blockSampler.holds
    let samplerW : Core.Law.LawFamily (environment (ty :: context))
        (space (.product blockTy (.real .nonneg))) := samplerWitness
    let collapseSafe : Safe (Collapsed.Code.collapse prior block) Measure.Set.univ :=
      Safe.bind priorSafe (Safe.bind blockSafe (Safe.ret (Safe.var (.tail .head))))
    let codeSafe : Safe (Code.blockWeight blockSampler.exhibit) Measure.Set.univ :=
      Safe.bind samplerSafe (Safe.ret (Safe.projectSecond (Safe.var .head)))
    let estHom : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (Code.blockWeight blockSampler.exhibit) codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (SFinite.mass (space blockTy))
        (Hom.comp (Laws.embed blockGrade (space blockTy))
          (Hom.comp (meaning block blockSafe)
            (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)))
    refine ⟨Hom.comp (Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty))
        (meaning (Collapsed.Code.collapse prior block) collapseSafe),
      estHom, Core.Law.lawDenotation _ collapseSafe, ⟨witness, fun x => ?_, fun x value => ?_⟩,
      codeSafe, fun _ _ => rfl⟩
    · exact Collapsed.collapse_law collapseSafe priorSafe blockSafe (encode x)
    · have hS : SFinite.bind (samplerW (value, encode x)) (SFinite.weightedLane (space blockTy)) =
          blockTarget (value, encode x) := samplerSat (value, x)
      have hSEq : SFinite.bind
            (Laws.embed .prob (space (.product blockTy (.real .nonneg)))
              (meaning blockSampler.exhibit samplerSafe (value, encode x)))
            (SFinite.weightedLane (space blockTy)) =
          Laws.embed blockGrade (space blockTy) (meaning block blockSafe (value, encode x)) :=
        ((congrArg (fun f => SFinite.bind (f (value, encode x)) (SFinite.weightedLane (space blockTy)))
            samplerReal).symm.trans hS).trans (congrArg (fun f => f (value, encode x)) hBlockDen)
      exact (blockWeight_mean_at samplerSafe codeSafe (value, encode x)).trans
        (congrArg (SFinite.mass (space blockTy)) hSEq)

/-- Stochastic collapsed-block density estimation at arbitrary QBS encoding,
result type, and block type (zero `FirstOrder` premises). -/
@[macro_inline, algorithm Core.Rules.Rank.qualifiedComposite, trust_claim] def estimateCollapsedAt {X : Core.Law.QSpace} {ty blockTy : Ty}
    {priorGrade blockGrade : Grade} {encode : Hom X (environment context)}
    {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (priorEstimate : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode ty reference) prior)
    (blockSampler : Core.Law.LawAnswer
      (Exact.Law.weightedSamplerAt
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode) blockTy)
      block) :
    Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference)
      (.bind prior (.bind block (.ret (.var (.tail .head))))) where
  exhibit := Code.collapsedEstimate priorEstimate.exhibit blockSampler.exhibit
  holds := by
    obtain ⟨priorTarget, priorEst, ⟨priorSafe, hPriorDen⟩, ⟨priorDens, priorSat, priorUnbiased⟩,
      priorCodeSafe, priorCodeReal⟩ := priorEstimate.holds
    obtain ⟨blockTarget, samplerWitness, ⟨blockSafe, hBlockDen⟩, samplerSat,
      samplerSafe, samplerReal⟩ := blockSampler.holds
    let samplerW : Core.Law.LawFamily (environment (ty :: context))
        (space (.product blockTy (.real .nonneg))) := samplerWitness
    let priorW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := priorDens
    let collapseSafe : Safe (Collapsed.Code.collapse prior block) Measure.Set.univ :=
      Safe.bind priorSafe (Safe.bind blockSafe (Safe.ret (Safe.var (.tail .head))))
    let blockWeak := blockSampler.exhibit.rename (Renaming.weaken (.real .nonneg))
    let blockWeakSafe : Safe blockWeak Measure.Set.univ :=
      Safe.rename blockSampler.exhibit (Renaming.weaken (.real .nonneg)) samplerSafe
    let mulVal : Val (.product blockTy (.real .nonneg) :: .real .nonneg :: ty :: context)
        (.real .nonneg) :=
      .mul (d := .nonneg) (e := .nonneg) rfl (.var (.tail .head)) (.projectSecond (.var .head))
    let mulValSafe : Safe mulVal Measure.Set.univ :=
      Safe.binary (.mul rfl) (Safe.var (.tail .head)) (Safe.projectSecond (Safe.var .head))
    let innerStepSafe : Safe (.bind blockWeak (.ret mulVal)) Measure.Set.univ :=
      Safe.bind blockWeakSafe (Safe.ret mulValSafe)
    let codeSafe : Safe (Code.collapsedEstimate priorEstimate.exhibit blockSampler.exhibit)
        Measure.Set.univ :=
      Safe.bind priorCodeSafe innerStepSafe
    let estHom : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (Code.collapsedEstimate priorEstimate.exhibit blockSampler.exhibit) codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    let blockMassW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (SFinite.mass (space blockTy))
        (Hom.comp (Laws.embed blockGrade (space blockTy))
          (Hom.comp (meaning block blockSafe)
            (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)))
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (QuasiBorel.Space.pair priorW blockMassW)
    refine ⟨Hom.comp (Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty))
        (meaning (Collapsed.Code.collapse prior block) collapseSafe),
      estHom, Core.Law.lawDenotation _ collapseSafe, ⟨witness, fun x => ?_, fun x value => ?_⟩,
      codeSafe, fun _ _ => rfl⟩
    · have hPriorEq : Laws.embed priorGrade (space ty) (meaning prior priorSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight priorW x) (reference x) :=
        (congrArg (fun f => f (encode x)) hPriorDen).symm.trans (priorSat x)
      change Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty)
          (meaning (Collapsed.Code.collapse prior block) collapseSafe (encode x)) = _
      rw [Collapsed.collapse_law collapseSafe priorSafe blockSafe (encode x), hPriorEq,
        SFinite.weight_weight]
      rfl
    · have hFinMeas : ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
        SFinite.weight_measurable finiteWeight
      have hSndMeas : ENNRealMeasurable (space (.product blockTy (.real .nonneg))).toMeasurable
          (fun draw => ENNReal.finite draw.2) :=
        SFinite.weight_measurable (Hom.comp finiteWeight (QuasiBorel.Space.second _ _))
      have hBlockMass :
          Measure.lintegral
              (Laws.embed .prob (space (.product blockTy (.real .nonneg)))
                (meaning blockSampler.exhibit samplerSafe (value, encode x))).val
              (fun draw => ENNReal.finite draw.2) =
            blockMassW (value, x) := by
        have hS : SFinite.bind (samplerW (value, encode x))
            (SFinite.weightedLane (space blockTy)) = blockTarget (value, encode x) :=
          samplerSat (value, x)
        have hSEq : SFinite.bind
              (Laws.embed .prob (space (.product blockTy (.real .nonneg)))
                (meaning blockSampler.exhibit samplerSafe (value, encode x)))
              (SFinite.weightedLane (space blockTy)) =
            Laws.embed blockGrade (space blockTy) (meaning block blockSafe (value, encode x)) :=
          ((congrArg (fun f => SFinite.bind (f (value, encode x)) (SFinite.weightedLane (space blockTy)))
              samplerReal).symm.trans hS).trans (congrArg (fun f => f (value, encode x)) hBlockDen)
        have hM := congrArg (SFinite.mass (space blockTy)) hSEq
        rw [SFinite.mass_bind] at hM
        refine Eq.trans ?_ hM
        refine Measure.lintegral_congr _ fun draw => ?_
        change ENNReal.finite draw.2 =
          SFinite.mass (space blockTy) (SFinite.scale (space blockTy)
            (ENNReal.finite draw.2, SFinite.pure (space blockTy) draw.1))
        rw [SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one]
      change Measure.lintegral
          (Laws.embed .prob (space (.real .nonneg))
            (meaning (Code.collapsedEstimate priorEstimate.exhibit blockSampler.exhibit) codeSafe
              (value, encode x))).val ENNReal.finite =
        ENNReal.mul (priorW (value, x)) (blockMassW (value, x))
      unfold Code.collapsedEstimate
      erw [bind_embed_everywhere priorEstimate.exhibit _ codeSafe priorCodeSafe innerStepSafe
          (value, encode x),
        SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
      have hInner : ∀ w : NNReal,
          Measure.lintegral
              (Laws.embed .prob (space (.real .nonneg))
                (meaning (.bind blockWeak (.ret mulVal)) innerStepSafe (w, value, encode x))).val
              ENNReal.finite =
            ENNReal.mul (ENNReal.finite w) (blockMassW (value, x)) := by
        intro w
        erw [bind_embed_everywhere blockWeak (.ret mulVal) innerStepSafe blockWeakSafe
            (Safe.ret mulValSafe) (w, value, encode x),
          SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
        have hBW : meaning blockWeak blockWeakSafe (w, value, encode x) =
            meaning blockSampler.exhibit samplerSafe (value, encode x) :=
          Safe.Meaning.weaken (bound := .real .nonneg) blockSampler.exhibit samplerSafe
            blockWeakSafe w (value, encode x)
        rw [hBW]
        have hRet : ∀ draw : (space (.product blockTy (.real .nonneg))).Carrier,
            Measure.lintegral
                (Laws.embed .prob (space (.real .nonneg))
                  (meaning (.ret mulVal) (Safe.ret mulValSafe) (draw, w, value, encode x))).val
                ENNReal.finite =
              ENNReal.mul (ENNReal.finite w) (ENNReal.finite draw.2) := by
          intro draw
          rw [Safe.Rules.ret_everywhere_of mulVal (Safe.ret mulValSafe) mulValSafe
              (draw, w, value, encode x),
            Safe.Values.binary_apply _ _ _ mulValSafe (Safe.var (.tail .head))
              (Safe.projectSecond (Safe.var .head)),
            Safe.Values.var_apply
              (context := .product blockTy (.real .nonneg) :: .real .nonneg :: ty :: context)
              (.tail .head) (Safe.var (.tail .head)) (draw, w, value, encode x),
            Safe.Rules.projectSecond_apply _ (Safe.projectSecond (Safe.var .head)) (Safe.var .head),
            Safe.Values.var_apply
              (context := .product blockTy (.real .nonneg) :: .real .nonneg :: ty :: context)
              .head (Safe.var .head) (draw, w, value, encode x),
            Ch.Meaning.Space.Laws.embed_unit]
          change Measure.lintegral (Measure.dirac _ (NNReal.mul w draw.2)) ENNReal.finite = _
          exact (Measure.lintegral_dirac _ _ hFinMeas).trans (ENNReal.finite_mul_finite w draw.2).symm
        refine (Measure.lintegral_congr _ hRet).trans ?_
        rw [Measure.lintegral_smul _ _ hSndMeas, hBlockMass]
      refine (Measure.lintegral_congr _ hInner).trans ?_
      refine (Measure.lintegral_congr _ fun w => ENNReal.mul_comm _ _).trans ?_
      erw [Measure.lintegral_smul _ _ hFinMeas, ENNReal.mul_comm]
      exact congrArg (fun m => ENNReal.mul m (blockMassW (value, x)))
        ((congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
            Measure.lintegral p.val.val ENNReal.finite) (priorCodeReal x value)).trans
          (priorUnbiased x value))

/-- Monte Carlo marginal-density estimation at arbitrary QBS encoding, latent
type, and result type (zero `FirstOrder` premises, no `[SFiniteKernel]` needed). -/
@[macro_inline, algorithm Core.Rules.Rank.qualifiedGeneral, trust_claim] def estimateMarginalAt {X : Core.Law.QSpace} {first ty : Ty}
    {firstGrade continuationGrade : Grade} {encode : Hom X (environment context)}
    {firstProgram : Code context firstGrade first}
    {continuation : Code (first :: context) continuationGrade ty}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (sampler : Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode first) firstProgram)
    (estimate : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt
        (QuasiBorel.Space.productMap (Hom.identity (space first)) encode) ty
        fun p : (QuasiBorel.Space.product (space first) X).Carrier => reference p.2)
      continuation) :
    Core.Law.LawAnswer (Weighted.Estimate.densityEstimateAt encode ty reference)
      (.bind firstProgram continuation) where
  exhibit := Code.marginalEstimate sampler.exhibit estimate.exhibit
  holds := by
    obtain ⟨firstTarget, samplerWitness, ⟨firstSafe, hFirstDen⟩, samplerSat,
      samplerSafe, samplerReal⟩ := sampler.holds
    let samplerW : Core.Law.LawFamily (environment context)
        (space (.product first (.real .nonneg))) := samplerWitness
    obtain ⟨contTarget, contEst, ⟨contSafe, hContDen⟩, ⟨contDens, contSat, contUnbiased⟩,
      contCodeSafe, contCodeReal⟩ := estimate.holds
    let contW : Hom (QuasiBorel.Space.product (space ty)
        (QuasiBorel.Space.product (space first) X)) SFinite.weightSpace := contDens
    let bindSafe : Safe (.bind firstProgram continuation) Measure.Set.univ :=
      Safe.bind firstSafe contSafe
    let sampWeak := sampler.exhibit.rename (Renaming.weaken ty)
    let sampWeakSafe : Safe sampWeak Measure.Set.univ :=
      Safe.rename sampler.exhibit (Renaming.weaken ty) samplerSafe
    let contRen := estimate.exhibit.rename
      (Renaming.lift (Renaming.lift (Renaming.skip (.product first (.real .nonneg)) (Renaming.weaken ty))))
    let contRenSafe : Safe contRen Measure.Set.univ :=
      Safe.rename estimate.exhibit _ contCodeSafe
    let mulVal : Val (.real .nonneg :: ty :: first :: .product first (.real .nonneg) :: ty :: context)
        (.real .nonneg) :=
      .mul (d := .nonneg) (e := .nonneg) rfl
        (.projectSecond (.var (.tail (.tail (.tail .head))))) (.var .head)
    let mulValSafe : Safe mulVal Measure.Set.univ :=
      Safe.binary (.mul rfl)
        (Safe.projectSecond (Safe.var (.tail (.tail (.tail .head))))) (Safe.var .head)
    let step4Safe : Safe (.bind contRen (.ret mulVal)) Measure.Set.univ :=
      Safe.bind contRenSafe (Safe.ret mulValSafe)
    let obsRetSafe : Safe (.ret (.var (.tail (.tail .head))) :
        Code (first :: .product first (.real .nonneg) :: ty :: context) .prob ty) Measure.Set.univ :=
      Safe.ret (Safe.var (.tail (.tail .head)))
    let step3Safe : Safe (.bind (.ret (.var (.tail (.tail .head)))) (.bind contRen (.ret mulVal)))
        Measure.Set.univ :=
      Safe.bind obsRetSafe step4Safe
    let latRetSafe : Safe (.ret (.projectFirst (.var .head)) :
        Code (.product first (.real .nonneg) :: ty :: context) .prob first) Measure.Set.univ :=
      Safe.ret (Safe.projectFirst (Safe.var .head))
    let step2Safe : Safe (.bind (.ret (.projectFirst (.var .head)))
        (.bind (.ret (.var (.tail (.tail .head)))) (.bind contRen (.ret mulVal))))
        Measure.Set.univ :=
      Safe.bind latRetSafe step3Safe
    let codeSafe : Safe (Code.marginalEstimate sampler.exhibit estimate.exhibit) Measure.Set.univ :=
      Safe.bind sampWeakSafe step2Safe
    let estHom : Hom (QuasiBorel.Space.product (space ty) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (Code.marginalEstimate sampler.exhibit estimate.exhibit) codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode)
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Weighted.Estimate.estimatorMean estHom
    have hMargMean : ∀ x y,
        witness (y, x) =
          Measure.lintegral
            (Laws.embed firstGrade (space first) (meaning firstProgram firstSafe (encode x))).val
            (fun u => contW (y, (u, x))) := by
      intro x y
      have hFinMeas : ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
        SFinite.weight_measurable finiteWeight
      rw [Weighted.Estimate.estimatorMean_apply]
      change Measure.lintegral
          (Laws.embed .prob (space (.real .nonneg))
            (meaning (Code.marginalEstimate sampler.exhibit estimate.exhibit) codeSafe
              (y, encode x))).val ENNReal.finite = _
      unfold Code.marginalEstimate
      erw [bind_embed_everywhere sampWeak _ codeSafe sampWeakSafe step2Safe (y, encode x),
        SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
      have hSW : meaning sampWeak sampWeakSafe (y, encode x) =
          meaning sampler.exhibit samplerSafe (encode x) :=
        Safe.Meaning.weaken (bound := ty) sampler.exhibit samplerSafe sampWeakSafe y (encode x)
      rw [hSW]
      have hInner : ∀ draw : (space (.product first (.real .nonneg))).Carrier,
          Measure.lintegral
              (Laws.embed .prob (space (.real .nonneg))
                (meaning (.bind (.ret (.projectFirst (.var .head)))
                    (.bind (.ret (.var (.tail (.tail .head)))) (.bind contRen (.ret mulVal))))
                  step2Safe (draw, y, encode x))).val ENNReal.finite =
            ENNReal.mul (ENNReal.finite draw.2) (contW (y, (draw.1, x))) := by
        intro draw
        erw [bind_embed_everywhere (.ret (.projectFirst (.var .head))) _ step2Safe latRetSafe
            step3Safe (draw, y, encode x),
          Safe.Rules.ret_everywhere_of _ latRetSafe (Safe.projectFirst (Safe.var .head))
            (draw, y, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        let projVal : Val (.product first (.real .nonneg) :: ty :: context) first :=
          .projectFirst (.var .head)
        have hProj : meaning projVal (Safe.projectFirst (Safe.var .head)) (draw, y, encode x) = draw.1 := by
          rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply]
          rfl
        change Measure.lintegral
            (Laws.embed .prob (space (.real .nonneg))
              (meaning (.bind (.ret (.var (.tail (.tail .head)))) (.bind contRen (.ret mulVal)))
                step3Safe (meaning projVal (Safe.projectFirst (Safe.var .head)) (draw, y, encode x),
                  draw, y, encode x))).val ENNReal.finite = _
        rw [hProj]
        erw [bind_embed_everywhere (.ret (.var (.tail (.tail .head)))) _ step3Safe obsRetSafe
            step4Safe (draw.1, draw, y, encode x),
          Safe.Rules.ret_everywhere_of _ obsRetSafe (Safe.var (.tail (.tail .head)))
            (draw.1, draw, y, encode x),
          Safe.Values.var_apply (.tail (.tail .head)) (Safe.var (.tail (.tail .head)))
            (draw.1, draw, y, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Measure.lintegral
            (Laws.embed .prob (space (.real .nonneg))
              (meaning (.bind contRen (.ret mulVal)) step4Safe (y, draw.1, draw, y, encode x))).val
            ENNReal.finite = _
        erw [bind_embed_everywhere contRen (.ret mulVal) step4Safe contRenSafe
            (Safe.ret mulValSafe) (y, draw.1, draw, y, encode x),
          SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
        have hContR : meaning contRen contRenSafe (y, draw.1, draw, y, encode x) =
            meaning estimate.exhibit contCodeSafe (y, draw.1, encode x) :=
          rename_at estimate.exhibit contCodeSafe _ contRenSafe
            (y, draw.1, draw, y, encode x) (y, draw.1, encode x) fun boundVar => by
              cases boundVar with
              | head => rfl
              | tail v =>
                cases v with
                | head => rfl
                | tail _ => rfl
        rw [hContR]
        have hRet : ∀ w : NNReal,
            Measure.lintegral
                (Laws.embed .prob (space (.real .nonneg))
                  (meaning (.ret mulVal) (Safe.ret mulValSafe) (w, y, draw.1, draw, y, encode x))).val
                ENNReal.finite =
              ENNReal.mul (ENNReal.finite draw.2) (ENNReal.finite w) := by
          intro w
          rw [Safe.Rules.ret_everywhere_of mulVal (Safe.ret mulValSafe) mulValSafe
              (w, y, draw.1, draw, y, encode x),
            Safe.Values.binary_apply _ _ _ mulValSafe
              (Safe.projectSecond (Safe.var (.tail (.tail (.tail .head))))) (Safe.var .head),
            Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail (.tail .head)))),
            Safe.Values.var_apply
              (context := .real .nonneg :: ty :: first :: .product first (.real .nonneg) :: ty :: context)
              (.tail (.tail (.tail .head)))
              (Safe.var (.tail (.tail (.tail .head)))) (w, y, draw.1, draw, y, encode x),
            Safe.Values.var_apply
              (context := .real .nonneg :: ty :: first :: .product first (.real .nonneg) :: ty :: context)
              .head (Safe.var .head) (w, y, draw.1, draw, y, encode x),
            Ch.Meaning.Space.Laws.embed_unit]
          change Measure.lintegral (Measure.dirac _ (NNReal.mul draw.2 w)) ENNReal.finite = _
          exact (Measure.lintegral_dirac _ _ hFinMeas).trans (ENNReal.finite_mul_finite draw.2 w).symm
        refine (Measure.lintegral_congr _ hRet).trans ?_
        erw [Measure.lintegral_smul _ _ hFinMeas]
        exact congrArg (ENNReal.mul (ENNReal.finite draw.2))
          ((congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
              Measure.lintegral p.val.val ENNReal.finite) (contCodeReal (draw.1, x) y)).trans
            (contUnbiased (draw.1, x) y))
      refine (Measure.lintegral_congr _ hInner).trans ?_
      have hS : SFinite.bind (samplerW (encode x)) (SFinite.weightedLane (space first)) =
          firstTarget (encode x) := samplerSat x
      have hSEq : SFinite.bind
            (Laws.embed .prob (space (.product first (.real .nonneg)))
              (meaning sampler.exhibit samplerSafe (encode x)))
            (SFinite.weightedLane (space first)) =
          Laws.embed firstGrade (space first) (meaning firstProgram firstSafe (encode x)) :=
        ((congrArg (fun f => SFinite.bind (f (encode x)) (SFinite.weightedLane (space first)))
            samplerReal).symm.trans hS).trans (congrArg (fun f => f (encode x)) hFirstDen)
      rw [← hSEq]
      let testHom : Hom (space first) SFinite.weightSpace :=
        Hom.comp contW (QuasiBorel.Space.pair (Hom.constant _ _ y)
          (QuasiBorel.Space.pair (Hom.identity (space first)) (Hom.constant _ X x)))
      let sampCode : Code context .prob (.product first (.real .nonneg)) := sampler.exhibit
      change Measure.lintegral
          (Laws.embed .prob (space (.product first (.real .nonneg)))
            (meaning sampCode samplerSafe (encode x))).val
          (fun draw => ENNReal.mul (ENNReal.finite draw.2) (testHom draw.1)) =
        Measure.lintegral
          (SFinite.bind
            (Laws.embed .prob (space (.product first (.real .nonneg)))
              (meaning sampCode samplerSafe (encode x)))
            (SFinite.weightedLane (space first))).val
          testHom.apply
      rw [SFinite.bind_val, Measure.lintegral_bind _ _ (SFinite.weight_measurable testHom)]
      refine Measure.lintegral_congr _ fun draw => ?_
      exact (SFinite.lintegral_weightedLane testHom draw).symm
    refine ⟨Hom.comp (Laws.embed (Grade.join firstGrade continuationGrade) (space ty))
        (meaning (.bind firstProgram continuation) bindSafe),
      estHom, Core.Law.lawDenotation _ bindSafe,
      ⟨witness, fun x => ?_, fun x value => (Weighted.Estimate.estimatorMean_apply estHom value x).symm⟩,
      codeSafe, fun _ _ => rfl⟩
    let firstLaw : SFinite.Law (space first) :=
      Laws.embed firstGrade (space first) (meaning firstProgram firstSafe (encode x))
    let kernel : Hom (QuasiBorel.Space.product (space first) (space ty))
        (SFinite.object (space ty)) :=
      Hom.comp (SFinite.weightedPoint (space ty))
        (QuasiBorel.Space.pair
          (Hom.comp contW
            (QuasiBorel.Space.pair (QuasiBorel.Space.second (space first) (space ty))
              (QuasiBorel.Space.pair (QuasiBorel.Space.first (space first) (space ty))
                (Hom.constant _ X x))))
          (QuasiBorel.Space.second (space first) (space ty)))
    change Laws.embed (Grade.join firstGrade continuationGrade) (space ty)
        (meaning (.bind firstProgram continuation) bindSafe (encode x)) = _
    erw [bind_embed_everywhere firstProgram continuation bindSafe firstSafe contSafe (encode x)]
    have hStep1 :
        SFinite.bind firstLaw
            (Hom.comp (Laws.embed continuationGrade (space ty))
              (Hom.comp (meaning continuation contSafe)
                (QuasiBorel.Space.pair (Hom.identity (space first))
                  (Hom.constant (space first) (environment context) (encode x))))) =
          SFinite.bind firstLaw
            (SFinite.bindContext (Hom.constant (space first) (SFinite.object (space ty)) (reference x))
              kernel) := by
      refine congrArg (SFinite.bind firstLaw) (Hom.ext fun u => ?_)
      have hContAt : Laws.embed continuationGrade (space ty)
          (meaning continuation contSafe (u, encode x)) =
          SFinite.weight (Density.Law.sectionWeight contW (u, x)) (reference x) := by
        have hC := contSat (u, x)
        rw [hContDen] at hC
        exact hC
      change Laws.embed continuationGrade (space ty) (meaning continuation contSafe (u, encode x)) =
        SFinite.bindContext (Hom.constant (space first) (SFinite.object (space ty)) (reference x))
          kernel u
      rw [hContAt, SFinite.weight_apply, SFinite.bindContext_apply]
      rfl
    refine hStep1.trans ((SFinite.bind_comm firstLaw (reference x) kernel).trans ?_)
    rw [SFinite.weight_apply]
    refine congrArg (SFinite.bind (reference x)) (Hom.ext fun y => ?_)
    rw [SFinite.bindContext_apply]
    let uWeight : Hom (space first) SFinite.weightSpace :=
      Hom.comp contW (QuasiBorel.Space.pair (Hom.constant _ _ y)
        (QuasiBorel.Space.pair (Hom.identity (space first)) (Hom.constant _ X x)))
    have hSwap :
        QuasiBorel.Space.curry
            (Hom.comp kernel (QuasiBorel.Space.swap (space ty) (space first))) y =
          Hom.comp (SFinite.scale (space ty))
            (QuasiBorel.Space.pair uWeight
              (Hom.constant (space first) (SFinite.object (space ty)) (SFinite.pure (space ty) y))) :=
      Hom.ext fun _ => rfl
    have hMargEq : Measure.lintegral firstLaw.val uWeight.apply = witness (y, x) :=
      (hMargMean x y).symm
    change SFinite.bind firstLaw
        (QuasiBorel.Space.curry (Hom.comp kernel (QuasiBorel.Space.swap (space ty) (space first))) y) =
      SFinite.weightedPoint (space ty) (witness (y, x), y)
    rw [hSwap, SFinite.bind_scale_weight, hMargEq]
    rfl

/-- Product-density estimation at arbitrary QBS encoding and arbitrary factor
types (zero `FirstOrder` premises). -/
@[macro_inline, algorithm Core.Rules.Rank.qualifiedComposite, trust_claim] def estimateJointAt {X : Core.Law.QSpace} {first second : Ty}
    {left right : Grade} {encode : Hom X (environment context)}
    {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    {firstReference : X.Carrier → SFinite.Law (space first)}
    {secondReference : X.Carrier → SFinite.Law (space second)}
    (firstEstimate : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode first firstReference) firstProgram)
    (secondEstimate : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt
        (QuasiBorel.Space.productMap (Hom.identity (space first)) encode) second
        fun p : (QuasiBorel.Space.product (space first) X).Carrier => secondReference p.2)
      secondProgram) :
    Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode (.product first second)
        fun x => SFinite.product (space first) (space second) (firstReference x, secondReference x))
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) where
  exhibit := jointDensityCode firstEstimate.exhibit secondEstimate.exhibit
  holds := by
    obtain ⟨firstTarget, firstEst, ⟨firstSafe, hFirstDen⟩, ⟨firstDens, firstSat, firstUnbiased⟩,
      firstCodeSafe, firstCodeReal⟩ := firstEstimate.holds
    obtain ⟨secondTarget, secondEst, ⟨secondSafe, hSecondDen⟩, ⟨secondDens, secondSat, secondUnbiased⟩,
      secondCodeSafe, secondCodeReal⟩ := secondEstimate.holds
    let firstW : Hom (QuasiBorel.Space.product (space first) X) SFinite.weightSpace := firstDens
    let secondW : Hom (QuasiBorel.Space.product (space second)
        (QuasiBorel.Space.product (space first) X)) SFinite.weightSpace := secondDens
    let pairRetVal : Val (second :: first :: context) (.product first second) :=
      .pair (.var (.tail .head)) (.var .head)
    let pairRetSafe : Safe (.ret pairRetVal) Measure.Set.univ :=
      Safe.ret (Safe.pair (Safe.var (.tail .head)) (Safe.var .head))
    let innerProgSafe : Safe (.bind secondProgram (.ret pairRetVal)) Measure.Set.univ :=
      Safe.bind secondSafe pairRetSafe
    let jointProgSafe : Safe (.bind firstProgram (.bind secondProgram (.ret pairRetVal)))
        Measure.Set.univ :=
      Safe.bind firstSafe innerProgSafe
    let firstRen := firstEstimate.exhibit.rename (Renaming.lift (Renaming.weaken (.product first second)))
    let firstRenSafe : Safe firstRen Measure.Set.univ :=
      Safe.rename firstEstimate.exhibit _ firstCodeSafe
    let secondRen := secondEstimate.exhibit.rename
      (Renaming.lift (Renaming.lift
        (beneathThree (context := context) (top := .real .nonneg) (middle := first)
          (bottom := .product first second))))
    let secondRenSafe : Safe secondRen Measure.Set.univ :=
      Safe.rename secondEstimate.exhibit _ secondCodeSafe
    let prodVal : Val (.real .nonneg :: second :: first :: .real .nonneg :: first ::
        .product first second :: context) (.real .nonneg) :=
      .mul (d := .nonneg) (e := .nonneg) rfl (.var .head) (.var (.tail (.tail (.tail .head))))
    let prodValSafe : Safe prodVal Measure.Set.univ :=
      Safe.binary (.mul rfl) (Safe.var .head) (Safe.var (.tail (.tail (.tail .head))))
    let s5Safe : Safe (.bind secondRen (.ret prodVal)) Measure.Set.univ :=
      Safe.bind secondRenSafe (Safe.ret prodValSafe)
    let s4RetSafe : Safe (.ret (.projectSecond (.var (.tail (.tail (.tail .head))))) :
        Code (first :: .real .nonneg :: first :: .product first second :: context) .prob second)
        Measure.Set.univ :=
      Safe.ret (Safe.projectSecond (Safe.var (.tail (.tail (.tail .head)))))
    let s4Safe : Safe (.bind (.ret (.projectSecond (.var (.tail (.tail (.tail .head))))))
        (.bind secondRen (.ret prodVal))) Measure.Set.univ :=
      Safe.bind s4RetSafe s5Safe
    let s3RetSafe : Safe (.ret (.var (.tail .head)) :
        Code (.real .nonneg :: first :: .product first second :: context) .prob first)
        Measure.Set.univ :=
      Safe.ret (Safe.var (.tail .head))
    let s3Safe : Safe (.bind (.ret (.var (.tail .head)))
        (.bind (.ret (.projectSecond (.var (.tail (.tail (.tail .head))))))
          (.bind secondRen (.ret prodVal)))) Measure.Set.univ :=
      Safe.bind s3RetSafe s4Safe
    let s2Safe : Safe (.bind firstRen (.bind (.ret (.var (.tail .head)))
        (.bind (.ret (.projectSecond (.var (.tail (.tail (.tail .head))))))
          (.bind secondRen (.ret prodVal))))) Measure.Set.univ :=
      Safe.bind firstRenSafe s3Safe
    let s1RetSafe : Safe (.ret (.projectFirst (.var .head)) :
        Code (.product first second :: context) .prob first) Measure.Set.univ :=
      Safe.ret (Safe.projectFirst (Safe.var .head))
    let codeSafe : Safe (jointDensityCode firstEstimate.exhibit secondEstimate.exhibit)
        Measure.Set.univ :=
      Safe.bind s1RetSafe s2Safe
    let estHom : Hom (QuasiBorel.Space.product (space (.product first second)) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (jointDensityCode firstEstimate.exhibit secondEstimate.exhibit) codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space (.product first second))) encode)
    let witness : Hom (QuasiBorel.Space.product (space (.product first second)) X)
        SFinite.weightSpace :=
      Hom.comp SFinite.weightMul
        (QuasiBorel.Space.pair
          (Hom.comp firstW
            (QuasiBorel.Space.pair
              (Hom.comp (QuasiBorel.Space.first (space first) (space second))
                (QuasiBorel.Space.first (space (.product first second)) X))
              (QuasiBorel.Space.second (space (.product first second)) X)))
          (Hom.comp secondW
            (QuasiBorel.Space.pair
              (Hom.comp (QuasiBorel.Space.second (space first) (space second))
                (QuasiBorel.Space.first (space (.product first second)) X))
              (QuasiBorel.Space.pair
                (Hom.comp (QuasiBorel.Space.first (space first) (space second))
                  (QuasiBorel.Space.first (space (.product first second)) X))
                (QuasiBorel.Space.second (space (.product first second)) X)))))
    refine ⟨Hom.comp (Laws.embed (Grade.join left (Grade.join right .prob)) (space (.product first second)))
        (meaning (.bind firstProgram (.bind secondProgram (.ret pairRetVal))) jointProgSafe),
      estHom, Core.Law.lawDenotation _ jointProgSafe, ⟨witness, fun x => ?_, fun x point => ?_⟩,
      codeSafe, fun _ _ => rfl⟩
    · have hFirstAt : Laws.embed left (space first) (meaning firstProgram firstSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight firstW x) (firstReference x) :=
        (congrArg (fun f => f (encode x)) hFirstDen).symm.trans (firstSat x)
      have hSecondAt : ∀ a : (space first).Carrier,
          Laws.embed right (space second) (meaning secondProgram secondSafe (a, encode x)) =
            SFinite.weight (Density.Law.sectionWeight secondW (a, x)) (secondReference x) := by
        intro a
        have hS := secondSat (a, x)
        rw [hSecondDen] at hS
        exact hS
      change Laws.embed (Grade.join left (Grade.join right .prob)) (space (.product first second))
          (meaning (.bind firstProgram (.bind secondProgram (.ret pairRetVal))) jointProgSafe
            (encode x)) =
        SFinite.weight (Density.Law.sectionWeight witness x)
          (SFinite.product (space first) (space second) (firstReference x, secondReference x))
      erw [bind_embed_everywhere firstProgram _ jointProgSafe firstSafe innerProgSafe (encode x),
        hFirstAt, SFinite.bind_weight, SFinite.weight_apply, SFinite.product_bind]
      refine congrArg (SFinite.bind (firstReference x)) (Hom.ext fun a => ?_)
      rw [SFinite.bindContext_apply]
      change SFinite.scale (space (.product first second))
          (firstW (a, x),
            Laws.embed (Grade.join right .prob) (space (.product first second))
              (meaning (.bind secondProgram (.ret pairRetVal)) innerProgSafe (a, encode x))) = _
      erw [bind_embed_everywhere secondProgram (.ret pairRetVal) innerProgSafe secondSafe
          pairRetSafe (a, encode x),
        hSecondAt a, SFinite.bind_weight, ← SFinite.weight_const (firstW (a, x)) (SFinite.bind _ _),
        SFinite.weight_bind]
      refine congrArg (SFinite.bind (secondReference x)) (Hom.ext fun b => ?_)
      change SFinite.weight (Hom.constant _ SFinite.weightSpace (firstW (a, x)))
          (SFinite.scale (space (.product first second))
            (secondW (b, (a, x)),
              Laws.embed .prob (space (.product first second))
                (meaning (.ret pairRetVal) pairRetSafe (b, a, encode x)))) =
        SFinite.weightedPoint (space (.product first second))
          (ENNReal.mul (firstW (a, x)) (secondW (b, (a, x))), (a, b))
      rw [Safe.Rules.ret_everywhere_of pairRetVal pairRetSafe
          (Safe.pair (Safe.var (.tail .head)) (Safe.var .head)) (b, a, encode x),
        Safe.Rules.pair_apply _ _ (Safe.pair (Safe.var (.tail .head)) (Safe.var .head))
          (Safe.var (.tail .head)) (Safe.var .head),
        Safe.Values.var_apply (context := second :: first :: context) (.tail .head)
          (Safe.var (.tail .head)) (b, a, encode x),
        Safe.Values.var_apply (context := second :: first :: context) .head
          (Safe.var .head) (b, a, encode x),
        Ch.Meaning.Space.Laws.embed_unit, SFinite.weight_const, SFinite.scale_scale]
      rfl
    · have hFinMeas : ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
        SFinite.weight_measurable finiteWeight
      change Measure.lintegral
          (Laws.embed .prob (space (.real .nonneg))
            (meaning (jointDensityCode firstEstimate.exhibit secondEstimate.exhibit) codeSafe
              (point, encode x))).val ENNReal.finite =
        ENNReal.mul (firstW (point.1, x)) (secondW (point.2, (point.1, x)))
      unfold jointDensityCode
      erw [bind_embed_everywhere (.ret (.projectFirst (.var .head))) _ codeSafe s1RetSafe s2Safe
          (point, encode x),
        Safe.Rules.ret_everywhere_of _ s1RetSafe (Safe.projectFirst (Safe.var .head))
          (point, encode x),
        Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
      let p1Val : Val (.product first second :: context) first := .projectFirst (.var .head)
      have hP1 : meaning p1Val (Safe.projectFirst (Safe.var .head)) (point, encode x) = point.1 := by
        rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply]
        rfl
      change Measure.lintegral
          (Laws.embed .prob (space (.real .nonneg))
            (meaning (.bind firstRen _) s2Safe
              (meaning p1Val (Safe.projectFirst (Safe.var .head)) (point, encode x),
                point, encode x))).val ENNReal.finite = _
      rw [hP1]
      erw [bind_embed_everywhere firstRen _ s2Safe firstRenSafe s3Safe (point.1, point, encode x),
        SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
      have hFirstR : meaning firstRen firstRenSafe (point.1, point, encode x) =
          meaning firstEstimate.exhibit firstCodeSafe (point.1, encode x) :=
        rename_at firstEstimate.exhibit firstCodeSafe _ firstRenSafe (point.1, point, encode x)
          (point.1, encode x) fun boundVar => by cases boundVar <;> rfl
      rw [hFirstR]
      have hInner : ∀ w1 : NNReal,
          Measure.lintegral
              (Laws.embed .prob (space (.real .nonneg))
                (meaning (.bind (.ret (.var (.tail .head))) _) s3Safe
                  (w1, point.1, point, encode x))).val ENNReal.finite =
            ENNReal.mul (ENNReal.finite w1) (secondW (point.2, (point.1, x))) := by
        intro w1
        erw [bind_embed_everywhere (.ret (.var (.tail .head))) _ s3Safe s3RetSafe s4Safe
            (w1, point.1, point, encode x),
          Safe.Rules.ret_everywhere_of _ s3RetSafe (Safe.var (.tail .head))
            (w1, point.1, point, encode x),
          Safe.Values.var_apply
            (context := .real .nonneg :: first :: .product first second :: context)
            (.tail .head) (Safe.var (.tail .head))
            (w1, point.1, point, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Measure.lintegral
            (Laws.embed .prob (space (.real .nonneg))
              (meaning (.bind (.ret (.projectSecond (.var (.tail (.tail (.tail .head)))))) _)
                s4Safe (point.1, w1, point.1, point, encode x))).val ENNReal.finite = _
        erw [bind_embed_everywhere (.ret (.projectSecond (.var (.tail (.tail (.tail .head)))))) _
            s4Safe s4RetSafe s5Safe (point.1, w1, point.1, point, encode x),
          Safe.Rules.ret_everywhere_of _ s4RetSafe
            (Safe.projectSecond (Safe.var (.tail (.tail (.tail .head)))))
            (point.1, w1, point.1, point, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        let p2Val : Val (first :: .real .nonneg :: first :: .product first second :: context) second :=
          .projectSecond (.var (.tail (.tail (.tail .head))))
        have hP2 : meaning p2Val
            (Safe.projectSecond (Safe.var (.tail (.tail (.tail .head)))))
            (point.1, w1, point.1, point, encode x) = point.2 := by
          rw [Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail (.tail .head)))),
            Safe.Values.var_apply]
          rfl
        change Measure.lintegral
            (Laws.embed .prob (space (.real .nonneg))
              (meaning (.bind secondRen (.ret prodVal)) s5Safe
                (meaning p2Val
                    (Safe.projectSecond (Safe.var (.tail (.tail (.tail .head)))))
                    (point.1, w1, point.1, point, encode x),
                  point.1, w1, point.1, point, encode x))).val ENNReal.finite = _
        rw [hP2]
        erw [bind_embed_everywhere secondRen (.ret prodVal) s5Safe secondRenSafe
            (Safe.ret prodValSafe) (point.2, point.1, w1, point.1, point, encode x),
          SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
        have hSecondR : meaning secondRen secondRenSafe
            (point.2, point.1, w1, point.1, point, encode x) =
            meaning secondEstimate.exhibit secondCodeSafe (point.2, point.1, encode x) :=
          rename_at secondEstimate.exhibit secondCodeSafe _ secondRenSafe
            (point.2, point.1, w1, point.1, point, encode x) (point.2, point.1, encode x)
            fun boundVar => by
              cases boundVar with
              | head => rfl
              | tail v =>
                cases v with
                | head => rfl
                | tail _ => rfl
        rw [hSecondR]
        have hRet : ∀ w2 : NNReal,
            Measure.lintegral
                (Laws.embed .prob (space (.real .nonneg))
                  (meaning (.ret prodVal) (Safe.ret prodValSafe)
                    (w2, point.2, point.1, w1, point.1, point, encode x))).val ENNReal.finite =
              ENNReal.mul (ENNReal.finite w1) (ENNReal.finite w2) := by
          intro w2
          rw [Safe.Rules.ret_everywhere_of prodVal (Safe.ret prodValSafe) prodValSafe
              (w2, point.2, point.1, w1, point.1, point, encode x),
            Safe.Values.binary_apply _ _ _ prodValSafe (Safe.var .head)
              (Safe.var (.tail (.tail (.tail .head)))),
            Safe.Values.var_apply
              (context := .real .nonneg :: second :: first :: .real .nonneg :: first ::
                .product first second :: context)
              .head (Safe.var .head)
              (w2, point.2, point.1, w1, point.1, point, encode x),
            Safe.Values.var_apply
              (context := .real .nonneg :: second :: first :: .real .nonneg :: first ::
                .product first second :: context)
              (.tail (.tail (.tail .head)))
              (Safe.var (.tail (.tail (.tail .head))))
              (w2, point.2, point.1, w1, point.1, point, encode x),
            Ch.Meaning.Space.Laws.embed_unit]
          change Measure.lintegral (Measure.dirac _ (NNReal.mul w2 w1)) ENNReal.finite = _
          exact (Measure.lintegral_dirac _ _ hFinMeas).trans
            ((ENNReal.finite_mul_finite w2 w1).symm.trans (ENNReal.mul_comm _ _))
        refine (Measure.lintegral_congr _ hRet).trans ?_
        erw [Measure.lintegral_smul _ _ hFinMeas]
        exact congrArg (ENNReal.mul (ENNReal.finite w1))
          ((congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
              Measure.lintegral p.val.val ENNReal.finite)
            (secondCodeReal (point.1, x) point.2)).trans
            (secondUnbiased (point.1, x) point.2))
      refine (Measure.lintegral_congr _ hInner).trans ?_
      refine (Measure.lintegral_congr _ fun w1 => ENNReal.mul_comm _ _).trans ?_
      erw [Measure.lintegral_smul _ _ hFinMeas, ENNReal.mul_comm]
      exact congrArg (fun m => ENNReal.mul m (secondW (point.2, (point.1, x))))
        ((congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
            Measure.lintegral p.val.val ENNReal.finite) (firstCodeReal x point.1)).trans
          (firstUnbiased x point.1))

end LawQBS

end RePPL.Inference.Weighted.Estimators.EstimateBind
