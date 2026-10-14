import RePPL.Ag.Templates.Estimate
import RePPL.Ag.Templates.Collapsed
import RePPL.Ag.Continuous.Joint
import Problib.Measure.Kernel.Density.Rules
import Problib.Inference.Density
import Trust.Claim

/-! Density estimates of binds.

The exact density request does not survive a bind that forgets its first
draw: the density of `x ← P; K` at `y` integrates `K`'s density at `y` over
`x`, and no Church value computes that integral. A density estimate composes
where the exact request does not, because it draws `x` instead of integrating
it out. Each rule here is stated where its exact twin is stated, with the same
reference, the same encoding and, where the twin has code, the same code
former, and each conclusion is spelled in literal program syntax.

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
  continuation's estimate at the draw. It has no exact twin with code.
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

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx}

/-! ### Means of interpreted code -/

section Means

variable {environment : FirstOrderContext context}

/-- Integrating against an interpreted bind integrates the continuation's law
at each first draw. -/
@[trust_claim] theorem lintegral_interpretation_bind {first ty : Ty} {left right : Grade}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {firstCode : Code context left first} {body : Code (first :: context) right ty}
    (firstMeaning : Interpretation environment firstType firstCode)
    (bodyMeaning : Interpretation (FirstOrderContext.cons firstType environment) result body)
    (input : Env base context) {function : ty.denote base → ENNReal}
    (measurable : ENNRealMeasurable result.space function) :
    lintegral (⟦firstMeaning.bind bodyMeaning⟧ input) function =
      lintegral (⟦firstMeaning⟧ input)
        (fun value => lintegral (⟦bodyMeaning⟧ (value, input)) function) := by
  change lintegral ((firstMeaning.meaning.bind bodyMeaning.meaning).kernel input) function = _
  rw [Meaning.bind_apply, Measure.lintegral_bind _ _ measurable]
  rfl

/-- Integrating against a bind whose first program is a point mass at
`value` integrates the continuation's law at `value`. -/
@[trust_claim] theorem lintegral_dirac_bind {first ty : Ty} {left right : Grade}
    {firstType : FirstOrder first} {result : FirstOrder ty}
    {firstCode : Code context left first}
    (firstMeaning : Interpretation environment firstType firstCode)
    {body : Code (first :: context) right ty}
    (bodyMeaning : Interpretation (FirstOrderContext.cons firstType environment) result body)
    {input : Env base context} {value : first.denote base}
    (law : ⟦firstMeaning⟧ input = Measure.dirac firstType.space value)
    (function : ty.denote base → ENNReal) :
    lintegral (⟦firstMeaning.bind bodyMeaning⟧ input) function =
      lintegral (⟦bodyMeaning⟧ (value, input)) function :=
  congrArg (fun law => lintegral law function) (dirac_bind_apply _ _ law)

/-- Integrating against a point mass reads the integrand there. -/
@[trust_claim] theorem lintegral_of_dirac {ty : Ty} {grade : Grade} {result : FirstOrder ty}
    {code : Code context grade ty} (meaning : Interpretation environment result code)
    {input : Env base context} {value : ty.denote base}
    (law : ⟦meaning⟧ input = Measure.dirac result.space value) {function : ty.denote base → ENNReal}
    (functionMeasurable : ENNRealMeasurable result.space function) :
    lintegral (⟦meaning⟧ input) function = function value := by
  rw [law]
  exact lintegral_dirac result.space _ functionMeasurable

/-- A renamed interpretation's law, in the kernel notation the means use. -/
@[trust_claim] theorem rename_kernel {source target : Ctx} {ty : Ty} {grade : Grade}
    {sourceEnvironment : FirstOrderContext source} {result : FirstOrder ty}
    {code : Code source grade ty} (interpretation : Interpretation sourceEnvironment result code)
    (targetEnvironment : FirstOrderContext target) (contextMap : Renaming source target)
    (input : Env base target) :
    ⟦interpretation.rename targetEnvironment contextMap⟧ input =
      ⟦interpretation⟧ (contextMap.eval base input) :=
  rfl

/-- A weight's extended value, measurable on the Church weights. -/
@[trust_claim] theorem weight_measurable :
    ENNRealMeasurable FirstOrder.nnreal.space (fun weight : NNReal => ENNReal.finite weight) :=
  weight_value_measurable

end Means

/-! ### Joint draws (forward) -/

section Joint

variable {first second : Ty} {environment : FirstOrderContext context}

/-- The mean of the pair's estimate code is the second coordinate's mean at
the pair times the first's at the first coordinate: the second code runs
without reading the first's weight. -/
@[trust_claim] theorem jointDensityInterpretation_mean {firstType : FirstOrder first}
    {secondType : FirstOrder second} {firstCode : Code (first :: context) .prob .nnreal}
    {secondCode : Code (second :: first :: context) .prob .nnreal}
    (firstInner : Interpretation (FirstOrderContext.cons firstType environment) .nnreal firstCode)
    (secondInner : Interpretation
      (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType environment))
      .nnreal secondCode)
    (point : first.denote base × second.denote base) (input : Env base context) :
    lintegral (⟦jointDensityInterpretation (environment := environment) (firstType := firstType)
        (secondType := secondType) firstInner secondInner⟧ (point, input))
        (fun weight => ENNReal.finite weight) =
      ENNReal.mul
        (lintegral (⟦secondInner⟧ (point.2, (point.1, input)))
          (fun weight => ENNReal.finite weight))
        (lintegral (⟦firstInner⟧ (point.1, input)) (fun weight => ENNReal.finite weight)) := by
  refine (lintegral_dirac_bind _ _ rfl _).trans ?_
  refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
  refine (lintegral_congr (right := fun firstWeight => ENNReal.mul (ENNReal.finite firstWeight)
    (lintegral (⟦secondInner⟧ (point.2, (point.1, input))) (fun weight => ENNReal.finite weight)))
    _ fun firstWeight => ?_).trans ?_
  · refine (lintegral_dirac_bind _ _ rfl _).trans ?_
    refine (lintegral_dirac_bind _ _ rfl _).trans ?_
    refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
    refine (lintegral_congr _ fun secondWeight =>
      lintegral_of_dirac _ rfl weight_measurable).trans ?_
    rw [rename_kernel, Renaming.eval_lift, Renaming.eval_lift, beneathThree_eval]
    exact (lintegral_congr _ fun secondWeight =>
      (ENNReal.finite_mul_finite secondWeight firstWeight).symm.trans
        (ENNReal.mul_comm _ _)).trans (lintegral_smul _ _ weight_measurable)
  rw [rename_kernel, Renaming.eval_lift, Renaming.eval_weaken]
  refine (lintegral_congr _ fun firstWeight => ENNReal.mul_comm _ _).trans ?_
  exact lintegral_smul _ _ weight_measurable

variable {left right : Grade} {firstProgram : Code context left first}
  {secondProgram : Code (first :: context) right second}
  {result : FirstOrder (.product first second)} {encoding : Encoding source environment}
  {firstReference : Measure result.product_left.space}
  {secondReference : Measure result.product_right.space}

/-- `estimateJoint`: a pair drawn one coordinate after the other, the second
possibly reading the first, from an estimate of each coordinate's density, the
second's asked above the first draw. The code is `jointDensityCode`, the exact
joint density's code former, and the reference is `jointDerivative`'s product.
The mean is the product of the two means, since the second estimate never
reads the first's weight, and `semiproduct_withDensity_prod` makes that
product the pair's density. The product reference carries the second
reference's s-finiteness, which is all the law consumes. -/
@[macro_inline, template Rank.qualifiedComposite, trust_claim] def estimateJoint
    {secondFinite : Measure.SFinite secondReference}
    (firstEstimate : ChurchDensityEstimateAnswer source environment result.product_left left
      firstProgram (Kernel.const source firstReference) encoding)
    (secondEstimate : ChurchDensityEstimateAnswer
      (Space.product source result.product_left.space)
      (FirstOrderContext.cons result.product_left environment) result.product_right right
      secondProgram (Kernel.const _ secondReference)
      (Encoding.extend result.product_left (inner := encoding))) :
    ChurchDensityEstimateAnswer source environment result
      (Grade.join left (Grade.join right .prob))
      (.bind firstProgram (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head)))))
      (Kernel.const source (Measure.prod firstReference secondReference secondFinite))
      encoding where
  exhibit := jointDensityCode firstEstimate.exhibit secondEstimate.exhibit
  ledger := firstEstimate.ledger.append secondEstimate.ledger
  holds := by
    obtain ⟨firstMeaning, _, ⟨firstDensity, ⟨firstMeasurable, firstIsDensity⟩,
      firstUnbiased⟩, ⟨firstInner, rfl⟩⟩ := law_view firstEstimate
    obtain ⟨secondMeaning, _, ⟨secondDensity, ⟨secondMeasurable, secondIsDensity⟩,
      secondUnbiased⟩, ⟨secondInner, rfl⟩⟩ := law_view secondEstimate
    let pairEvidence : ValueEvidence
        (FirstOrderContext.cons result.product_right
          (FirstOrderContext.cons result.product_left environment)) result
        (.pair (.var (.tail .head)) (.var .head)) :=
      ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)⟩
    let pairMeaning : HigherOrder.FirstOrderInterpretation
        (FirstOrderContext.cons result.product_left environment) result
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head)))) :=
      secondMeaning.bind ⟨show HigherOrder.Interpretable
        (Phrase.pair (.var (.tail .head)) (.var .head)) from
        HigherOrder.Interpretable.of_pure pairEvidence.pure⟩
    let jointMeaning := firstMeaning.bind pairMeaning
    have fibersFinite : ∀ input : Env base context, Kernel.IsSFinite
        (secondMeaning.kernel.precomp (fun value => (value, input))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ environment.space input))) :=
      fun _ => secondMeaning.kernel_isSFinite.precomp _ _
    have jointLaw : ∀ input : Env base context, jointMeaning.kernel input =
        Measure.semiproduct (firstMeaning.kernel input)
          (secondMeaning.kernel.precomp (fun value => (value, input))
            (Space.pair_measurable (MeasurableMap.identity _)
              (MeasurableMap.constant _ environment.space input))) (fibersFinite input) := by
      intro input
      refine (HigherOrder.FirstOrderInterpretation.kernel_bind firstMeaning pairMeaning
        input).trans ?_
      unfold Measure.semiproduct
      congr 1
      apply Kernel.ext
      intro value
      rw [Kernel.attach_apply, Kernel.precomp_apply]
      exact HigherOrder.FirstOrderInterpretation.kernel_bind_ret result.product_right
        pairEvidence.pure pairMeaning (value, input) _
    let estimateMeaning := jointDensityInterpretation (environment := environment)
      (firstType := result.product_left) (secondType := result.product_right) firstInner
      secondInner
    apply law_view_of jointMeaning
    refine ⟨_, ⟨jointDensity firstDensity secondDensity,
      ⟨jointDensity_measurable firstMeasurable secondMeasurable, fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · have firstAt := firstIsDensity parameter
      rw [Kernel.precomp_apply] at firstAt
      rw [Kernel.precomp_apply, jointLaw, firstAt]
      exact Measure.semiproduct_withDensity_prod firstReference
        (Kernel.jointly_measurable_slice firstMeasurable parameter)
        secondReference secondFinite _ _
        (kernelDensity := fun pair => secondDensity (parameter, pair.1) pair.2)
        (secondMeasurable.comp
          (Space.pair_measurable
            (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
              (Space.first_measurable _ _))
            (Space.second_measurable _ _)))
        (fun value => secondIsDensity (parameter, value))
    exact
      { probability := fun _ => estimateMeaning.probability _
        mean_eq := fun pair =>
          (jointDensityInterpretation_mean (environment := environment)
            (firstType := result.product_left) (secondType := result.product_right) firstInner
            secondInner pair.2
            (encoding.encode pair.1)).trans
            (congr (congrArg ENNReal.mul (secondUnbiased.mean_eq ((pair.1, pair.2.1), pair.2.2)))
              (firstUnbiased.mean_eq (pair.1, pair.2.1))) }

end Joint

/-! ### Collapsed draws (back) -/

section Collapsed

variable {ty blockTy : Ty} {environment : FirstOrderContext context}

/-- At the point: the prior's estimate, then the block's weighted draw, and
the estimate times the draw's weight. -/
def Code.collapsedEstimate (priorCode : Code (ty :: context) .prob .nnreal)
    (blockCode : Code (ty :: context) .prob (.product blockTy .nnreal)) :
    Code (ty :: context) .prob .nnreal :=
  .bind priorCode (.bind (blockCode.rename (Renaming.weaken .nnreal))
    (.ret (.nnrealMul (.var (.tail .head)) (.snd (.var .head)))))

/-- The interpretation of `Code.collapsedEstimate`. -/
noncomputable def collapsedEstimateInterpretation {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {priorCode : Code (ty :: context) .prob .nnreal}
    {blockCode : Code (ty :: context) .prob (.product blockTy .nnreal)}
    (priorInner : Interpretation (FirstOrderContext.cons result environment) .nnreal priorCode)
    (blockInner : Interpretation (FirstOrderContext.cons result environment)
      (.product blockType .nnreal) blockCode) :
    Interpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.collapsedEstimate priorCode blockCode) :=
  priorInner.bind ((blockInner.rename _ (Renaming.weaken .nnreal)).bind
    (Interpretation.ret _ (ValueMeasurable.nnrealMul (ValueMeasurable.var _ (.tail .head))
      (ValueMeasurable.snd (leftType := blockType) (rightType := .nnreal)
        (ValueMeasurable.var _ .head)))))

/-- Its mean is the prior estimate's mean times the block's expected weight:
the block's draw never reads the prior's estimate. -/
@[trust_claim] theorem collapsedEstimate_mean {result : FirstOrder ty} {blockType : FirstOrder blockTy}
    {priorCode : Code (ty :: context) .prob .nnreal}
    {blockCode : Code (ty :: context) .prob (.product blockTy .nnreal)}
    (priorInner : Interpretation (FirstOrderContext.cons result environment) .nnreal priorCode)
    (blockInner : Interpretation (FirstOrderContext.cons result environment)
      (.product blockType .nnreal) blockCode)
    (point : ty.denote base) (input : Env base context) :
    lintegral (⟦collapsedEstimateInterpretation (environment := environment) (result := result)
        (blockType := blockType) priorInner blockInner⟧ (point, input))
        (fun weight => ENNReal.finite weight) =
      ENNReal.mul (lintegral (⟦priorInner⟧ (point, input)) (fun weight => ENNReal.finite weight))
        (lintegral (⟦blockInner⟧ (point, input)) drawWeight) := by
  refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
  refine (lintegral_congr (right := fun estimate => ENNReal.mul (ENNReal.finite estimate)
    (lintegral (⟦blockInner⟧ (point, input)) drawWeight)) _ fun estimate => ?_).trans ?_
  · refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
    refine (lintegral_congr _ fun draw => lintegral_of_dirac _ rfl weight_measurable).trans ?_
    rw [rename_kernel, Renaming.eval_weaken]
    exact (lintegral_congr _ fun (draw : blockTy.denote base × NNReal) =>
      (ENNReal.finite_mul_finite estimate draw.2).symm).trans
      (lintegral_smul _ _ (drawWeight_measurable _))
  refine (lintegral_congr _ fun estimate => ENNReal.mul_comm _ _).trans ?_
  refine (lintegral_smul _ _ weight_measurable).trans ?_
  exact ENNReal.mul_comm _ _

variable {priorGrade blockGrade : Grade} {result : FirstOrder ty}
  {blockType : FirstOrder blockTy} {prior : Code context priorGrade ty}
  {block : Code (ty :: context) blockGrade blockTy} {encoding : Encoding source environment}

/-- The block's mass at each drawn value, read from the block's own law at the
encoded parameters. -/
@[trust_claim] theorem kernelMass_measurable
    (blockMeaning : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) blockType block) :
    ENNRealMeasurable (Space.product source result.space)
      (fun pair => blockMeaning.kernel (pair.2, encoding.encode pair.1) Set.univ) :=
  (blockMeaning.kernel.precomp (Encoding.extend result (inner := encoding)).encode
    (Encoding.extend result (inner := encoding)).measurable).measurable (Space.univ _)

/-- `estimateCollapsed`: a draw kept after a block open in it, from an estimate
of the draw's density and a properly weighted sampler for the block at every
drawn value. The code multiplies the prior's estimate by the block's weight,
whose mean is the block's mass (`properlyWeighted_mass`). The program's law is
the prior reweighted by that mass (`collapse_apply`), so its density is the
prior's times the mass (`Measure.withDensity_withDensity`). The goal is the
literal syntax of `Code.collapse`. Its exact twin, `collapsed`, takes the mass
as code and is not registered. -/
@[macro_inline, template Rank.qualifiedComposite, trust_claim] def estimateCollapsed {reference : Kernel source result.space}
    (priorEstimate : ChurchDensityEstimateAnswer source environment result priorGrade prior
      reference encoding)
    (blockSampler : Encoded.ChurchWeightedSamplerAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) blockType block
      (Encoding.extend result (inner := encoding))) :
    ChurchDensityEstimateAnswer source environment result
      (Grade.join priorGrade (Grade.join blockGrade .prob))
      (.bind prior (.bind block (.ret (.var (.tail .head))))) reference encoding where
  exhibit := Code.collapsedEstimate priorEstimate.exhibit blockSampler.exhibit
  ledger := priorEstimate.ledger.append blockSampler.ledger
  holds := by
    obtain ⟨priorMeaning, _, ⟨priorDensity, ⟨priorMeasurable, priorIsDensity⟩,
      priorUnbiased⟩, ⟨priorInner, rfl⟩⟩ := law_view priorEstimate
    obtain ⟨blockMeaning, _, blockProperlyWeighted, ⟨blockInner, rfl⟩⟩ := law_view blockSampler
    let estimateMeaning := collapsedEstimateInterpretation (environment := environment)
      (result := result) (blockType := blockType) priorInner blockInner
    let collapsed : HigherOrder.FirstOrderInterpretation environment result
        (Code.collapse prior block) :=
      priorMeaning.bind (blockMeaning.bind ⟨by exact trivial⟩)
    apply law_view_of collapsed
    refine ⟨_,
      ⟨fun parameter point => ENNReal.mul (priorDensity parameter point)
          (blockMeaning.kernel (point, encoding.encode parameter) Set.univ),
        ⟨priorMeasurable.mul (kernelMass_measurable blockMeaning), fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · have priorAt := priorIsDensity parameter
      rw [Kernel.precomp_apply] at priorAt
      rw [Kernel.precomp_apply, kernel_collapse_apply result blockType collapsed, priorAt]
      have massMeasurable : ENNRealMeasurable result.space
          (fun point => blockMeaning.kernel (point, encoding.encode parameter) Set.univ) :=
        (blockMeaning.kernel.measurable (Space.univ _)).comp
          (Space.pair_measurable (MeasurableMap.identity result.space)
            (MeasurableMap.constant result.space environment.space (encoding.encode parameter)))
      exact Measure.withDensity_withDensity _
        (Kernel.jointly_measurable_slice priorMeasurable parameter) massMeasurable
    · exact
        { probability := fun _ => estimateMeaning.probability _
          mean_eq := fun pair =>
            (collapsedEstimate_mean (environment := environment) (result := result)
              (blockType := blockType) priorInner blockInner pair.2 (encoding.encode pair.1)).trans
              (congr (congrArg ENNReal.mul (priorUnbiased.mean_eq pair))
                (properlyWeighted_mass (blockProperlyWeighted pair))) }

/-- The block's weight, as the estimate read at the point. -/
def Code.blockWeight (blockCode : Code (ty :: context) .prob (.product blockTy .nnreal)) :
    Code (ty :: context) .prob .nnreal :=
  .bind blockCode (.ret (.snd (.var .head)))

/-- `massOfWeighted`: `estimateCollapsed` against the prior's own law, where
the prior's density is the unit, so the block's weight alone is the estimate.
Its mean is the block's mass, and the program's law is the prior's reweighted
by that mass (`collapse_apply`). It is tried before `estimateCollapsed`, which
matches the same goal. -/
@[macro_inline, template Rank.qualifiedOwnLaw, trust_claim] def massOfWeighted
    (meaning : Nonempty (Interpretation environment result prior))
    (blockSampler : Encoded.ChurchWeightedSamplerAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) blockType block
      (Encoding.extend result (inner := encoding))) :
    ChurchDensityEstimateAnswer source environment result
      (Grade.join priorGrade (Grade.join blockGrade .prob))
      (.bind prior (.bind block (.ret (.var (.tail .head)))))
      (encoding.read ⟦chosen meaning⟧) encoding where
  exhibit := Code.blockWeight blockSampler.exhibit
  ledger := blockSampler.ledger
  holds := by
    obtain ⟨blockMeaning, _, blockProperlyWeighted, ⟨blockInner, rfl⟩⟩ := law_view blockSampler
    let weightMeaning : Interpretation (FirstOrderContext.cons result environment) .nnreal
        (Code.blockWeight blockSampler.exhibit) :=
      blockInner.bind (Interpretation.ret _ (ValueMeasurable.snd (leftType := blockType)
        (rightType := .nnreal) (ValueMeasurable.var _ .head)))
    let collapsed : HigherOrder.FirstOrderInterpretation environment result
        (Code.collapse prior block) :=
      (HigherOrder.FirstOrderInterpretation.ofInterpretation (chosen meaning)).bind
        (blockMeaning.bind ⟨by exact trivial⟩)
    apply law_view_of collapsed
    refine ⟨_,
      ⟨fun parameter point => blockMeaning.kernel (point, encoding.encode parameter) Set.univ,
        ⟨kernelMass_measurable blockMeaning, fun parameter => ?_⟩, ?_⟩,
      ⟨weightMeaning, rfl⟩⟩
    · rw [Kernel.precomp_apply, kernel_collapse_apply result blockType collapsed,
        HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation (chosen meaning)]
      rfl
    · refine
        { probability := fun _ => weightMeaning.probability _
          mean_eq := fun pair => ?_ }
      refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
      refine (lintegral_congr _ fun draw => lintegral_of_dirac _ rfl weight_measurable).trans ?_
      exact properlyWeighted_mass (blockProperlyWeighted pair)

end Collapsed

/-! ### Marginals (down) -/

section Marginal

variable {first ty : Ty} {environment : FirstOrderContext context}

/-- At the point `y`: draw `(x, w)` from the sampler, read the continuation's
estimate at `y` above `x`, and return `w` times it. -/
def Code.marginalEstimate (sampler : Code context .prob (.product first .nnreal))
    (estimate : Code (ty :: first :: context) .prob .nnreal) : Code (ty :: context) .prob .nnreal :=
  .bind (sampler.rename (Renaming.weaken ty))
    (.bind (.ret (.fst (.var .head)))
      (.bind (.ret (.var (.tail (.tail .head))))
        (.bind (estimate.rename
            (Renaming.lift (Renaming.lift (Renaming.skip (.product first .nnreal)
              (Renaming.weaken ty)))))
          (.ret (.nnrealMul (.snd (.var (.tail (.tail (.tail .head))))) (.var .head))))))

/-- The interpretation of `Code.marginalEstimate`. -/
noncomputable def marginalEstimateInterpretation {firstType : FirstOrder first}
    {result : FirstOrder ty} {samplerCode : Code context .prob (.product first .nnreal)}
    {estimateCode : Code (ty :: first :: context) .prob .nnreal}
    (samplerInner : Interpretation environment (.product firstType .nnreal) samplerCode)
    (estimateInner : Interpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons firstType environment)) .nnreal
      estimateCode) :
    Interpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.marginalEstimate samplerCode estimateCode) :=
  (samplerInner.rename _ (Renaming.weaken ty)).bind
    ((Interpretation.ret (result := firstType) _ (ValueMeasurable.fst (leftType := firstType)
        (rightType := .nnreal) (ValueMeasurable.var _ .head))).bind
      ((Interpretation.ret (result := result) _ (ValueMeasurable.var _ (.tail (.tail .head)))).bind
        ((estimateInner.rename _ (Renaming.lift (Renaming.lift
            (Renaming.skip (.product first .nnreal) (Renaming.weaken ty))))).bind
          (Interpretation.ret _ (ValueMeasurable.nnrealMul
            (ValueMeasurable.snd (leftType := firstType) (rightType := .nnreal)
              (ValueMeasurable.var _ (.tail (.tail (.tail .head)))))
            (ValueMeasurable.var _ .head))))))

/-- Its mean at `y` is the sampler's weighted mean of the continuation
estimate's mean at `y` above each drawn value. -/
@[trust_claim] theorem marginalEstimate_mean {firstType : FirstOrder first} {result : FirstOrder ty}
    {samplerCode : Code context .prob (.product first .nnreal)}
    {estimateCode : Code (ty :: first :: context) .prob .nnreal}
    (samplerInner : Interpretation environment (.product firstType .nnreal) samplerCode)
    (estimateInner : Interpretation
      (FirstOrderContext.cons result (FirstOrderContext.cons firstType environment)) .nnreal
      estimateCode)
    (point : ty.denote base) (input : Env base context) :
    lintegral (⟦marginalEstimateInterpretation (environment := environment) (firstType := firstType)
        (result := result) samplerInner estimateInner⟧ (point, input))
        (fun weight => ENNReal.finite weight) =
      lintegral (⟦samplerInner⟧ input) (fun draw => ENNReal.mul (drawWeight draw)
        (lintegral (⟦estimateInner⟧ (point, (draw.1, input)))
          (fun weight => ENNReal.finite weight))) := by
  refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
  rw [rename_kernel, Renaming.eval_weaken]
  refine lintegral_congr _ fun draw => ?_
  refine (lintegral_dirac_bind _ _ rfl _).trans ?_
  refine (lintegral_dirac_bind _ _ rfl _).trans ?_
  refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
  refine (lintegral_congr _ fun estimate => lintegral_of_dirac _ rfl weight_measurable).trans ?_
  rw [rename_kernel, Renaming.eval_lift, Renaming.eval_lift, Renaming.eval_skip,
    Renaming.eval_weaken]
  exact (lintegral_congr _ fun estimate =>
    (ENNReal.finite_mul_finite draw.2 estimate).symm).trans
    (lintegral_smul _ _ weight_measurable)

variable {firstGrade continuationGrade : Grade} {firstType : FirstOrder first}
  {result : FirstOrder ty} {firstProgram : Code context firstGrade first}
  {continuation : Code (first :: context) continuationGrade ty}
  {encoding : Encoding source environment}

/-- `estimateMarginal`: a bind that keeps only the continuation's result, from
a properly weighted sampler for the first program and an estimate of the
continuation's density at every drawn value, against the reference read
through the first projection. The code draws a weighted value and returns its
weight times the continuation's estimate there. Proper weighting integrates the
draw out of the mean (`ProperlyWeighted.lintegral`), leaving `∫ b(x, y) P(dx)`,
and `densityBind` makes that integral the marginal's density. That law
integrates against the reference jointly in the parameters, so it asks the
reference's s-finiteness as a kernel. It has no exact twin with code: no Church
value computes the integral. -/
@[macro_inline, template Rank.qualifiedGeneral, trust_claim] def estimateMarginal {reference : Kernel source result.space}
    (sampler : Encoded.ChurchWeightedSamplerAnswer source environment firstType firstProgram encoding)
    (estimate : ChurchDensityEstimateAnswer (Space.product source firstType.space)
      (FirstOrderContext.cons firstType environment) result continuationGrade continuation
      (reference.precomp Prod.fst (Space.first_measurable source firstType.space))
      (Encoding.extend firstType (inner := encoding)))
    [referenceFinite : SFiniteKernel reference] :
    ChurchDensityEstimateAnswer source environment result (Grade.join firstGrade continuationGrade)
      (.bind firstProgram continuation) reference encoding where
  exhibit := Code.marginalEstimate sampler.exhibit estimate.exhibit
  ledger := sampler.ledger.append estimate.ledger
  holds := by
    obtain ⟨firstMeaning, _, samplerProperlyWeighted, ⟨samplerInner, rfl⟩⟩ := law_view sampler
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
        HigherOrder.FirstOrderInterpretation.kernel_bind firstMeaning continuationMeaning,
        Measure.bind_apply _ _ measurable]
      rfl
    let estimateMeaning := marginalEstimateInterpretation (environment := environment)
      (firstType := firstType) (result := result) samplerInner estimateInner
    apply law_view_of (firstMeaning.bind continuationMeaning)
    refine ⟨_,
      ⟨marginal.density, ⟨marginal.density_measurable, fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · rw [Kernel.precomp_apply, bindLaw]
      exact marginal.reconstruct parameter
    · refine
        { probability := fun _ => estimateMeaning.probability _
          mean_eq := fun pair => ?_ }
      have slice : ENNRealMeasurable firstType.space
          (fun value => continuationDensity (pair.1, value) pair.2) :=
        continuationMeasurable.comp (Space.pair_measurable
          (Space.pair_measurable (MeasurableMap.constant _ _ pair.1)
            (MeasurableMap.identity _))
          (MeasurableMap.constant _ _ pair.2))
      refine (marginalEstimate_mean (environment := environment) (firstType := firstType)
        (result := result) samplerInner estimateInner pair.2
        (encoding.encode pair.1)).trans ?_
      refine (lintegral_congr _ fun draw => congrArg (ENNReal.mul (drawWeight draw))
        (continuationUnbiased.mean_eq ((pair.1, draw.1), pair.2))).trans ?_
      exact (samplerProperlyWeighted pair.1).lintegral slice

end Marginal

/-! ### A change of reference -/

section Chain

variable {ty : Ty} {environment : FirstOrderContext context}

/-- At the point: two estimates, independent given the point, and their
product. -/
def Code.productEstimate (left right : Code (ty :: context) .prob .nnreal) :
    Code (ty :: context) .prob .nnreal :=
  .bind left (.bind (right.rename (Renaming.weaken .nnreal))
    (.ret (.nnrealMul (.var (.tail .head)) (.var .head))))

/-- The interpretation of `Code.productEstimate`. -/
noncomputable def productEstimateInterpretation {result : FirstOrder ty}
    {leftCode rightCode : Code (ty :: context) .prob .nnreal}
    (leftInner : Interpretation (FirstOrderContext.cons result environment) .nnreal leftCode)
    (rightInner : Interpretation (FirstOrderContext.cons result environment) .nnreal rightCode) :
    Interpretation (FirstOrderContext.cons result environment) .nnreal
      (Code.productEstimate leftCode rightCode) :=
  leftInner.bind ((rightInner.rename _ (Renaming.weaken .nnreal)).bind
    (Interpretation.ret _ (ValueMeasurable.nnrealMul (ValueMeasurable.var _ (.tail .head))
      (ValueMeasurable.var _ .head))))

/-- Its mean is the product of the two means. -/
@[trust_claim] theorem productEstimate_mean {result : FirstOrder ty}
    {leftCode rightCode : Code (ty :: context) .prob .nnreal}
    (leftInner : Interpretation (FirstOrderContext.cons result environment) .nnreal leftCode)
    (rightInner : Interpretation (FirstOrderContext.cons result environment) .nnreal rightCode)
    (point : ty.denote base) (input : Env base context) :
    lintegral (⟦productEstimateInterpretation (environment := environment) (result := result)
        leftInner rightInner⟧ (point, input))
        (fun weight => ENNReal.finite weight) =
      ENNReal.mul (lintegral (⟦leftInner⟧ (point, input)) (fun weight => ENNReal.finite weight))
        (lintegral (⟦rightInner⟧ (point, input)) (fun weight => ENNReal.finite weight)) := by
  refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
  refine (lintegral_congr (right := fun left => ENNReal.mul (ENNReal.finite left)
    (lintegral (⟦rightInner⟧ (point, input)) (fun weight => ENNReal.finite weight)))
    _ fun left => ?_).trans ?_
  · refine (lintegral_interpretation_bind _ _ _ weight_measurable).trans ?_
    refine (lintegral_congr _ fun right => lintegral_of_dirac _ rfl weight_measurable).trans ?_
    rw [rename_kernel, Renaming.eval_weaken]
    exact (lintegral_congr _ fun right =>
      (ENNReal.finite_mul_finite left right).symm).trans (lintegral_smul _ _ weight_measurable)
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
(`productEstimate_mean`), and so do the densities
(`Measure.withDensity_withDensity`). No goal determines `N`, so it is not
registered. -/
@[macro_inline, trust_claim] def estimateChain {reference : Kernel source result.space}
    (meaning : Nonempty (Interpretation environment result inner))
    (innerEstimate : ChurchDensityEstimateAnswer source environment result innerGrade inner
      reference encoding)
    (outerEstimate : ChurchDensityEstimateAnswer source environment result outerGrade outer
      (encoding.read ⟦chosen meaning⟧) encoding) :
    ChurchDensityEstimateAnswer source environment result outerGrade outer reference encoding where
  exhibit := Code.productEstimate innerEstimate.exhibit outerEstimate.exhibit
  ledger := innerEstimate.ledger.append outerEstimate.ledger
  holds := by
    let innerMeaning := chosen meaning
    obtain ⟨_, ⟨innerDensity, ⟨innerMeasurable, innerIsDensity⟩,
      innerUnbiased⟩, ⟨innerEstimateMeaning, rfl⟩⟩ := law_holds innerEstimate innerMeaning
    have outerHolds := law_holds_target outerEstimate
    generalize outerLawEq : familyView source environment result encoding.encode
      encoding.measurable outerEstimate.target = outerLaw at outerHolds
    obtain ⟨_, ⟨outerDensity, ⟨outerMeasurable, outerIsDensity⟩,
      outerUnbiased⟩, ⟨outerEstimateMeaning, rfl⟩⟩ := outerHolds
    let estimateMeaning := productEstimateInterpretation (environment := environment)
      (result := result) innerEstimateMeaning outerEstimateMeaning
    refine ⟨outerEstimate.target, _, outerEstimate.denotation,
      ⟨fun parameter point => ENNReal.mul (innerDensity parameter point)
          (outerDensity parameter point),
        ⟨innerMeasurable.mul outerMeasurable, fun parameter => ?_⟩, ?_⟩,
      ⟨estimateMeaning, rfl⟩⟩
    · have innerAt := innerIsDensity parameter
      have outerAt := outerIsDensity parameter
      change ⟦innerMeaning⟧ (encoding.encode parameter) =
        (reference parameter).withDensity (innerDensity parameter) at innerAt
      change outerLaw parameter =
        (⟦chosen meaning⟧ (encoding.encode parameter)).withDensity (outerDensity parameter)
        at outerAt
      rw [chosen_kernel meaning innerMeaning, innerAt] at outerAt
      subst outerLawEq
      exact outerAt.trans (Measure.withDensity_withDensity _
        (Kernel.jointly_measurable_slice innerMeasurable parameter)
        (Kernel.jointly_measurable_slice outerMeasurable parameter))
    · exact
        { probability := fun _ => estimateMeaning.probability _
          mean_eq := fun pair =>
            (productEstimate_mean (environment := environment) (result := result)
              innerEstimateMeaning outerEstimateMeaning pair.2
              (encoding.encode pair.1)).trans
              (congr (congrArg ENNReal.mul (innerUnbiased.mean_eq pair))
                (outerUnbiased.mean_eq pair)) }

end Chain

/-! ### Lifted programs -/

section Lift

variable {ty : Ty} {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encoding : Encoding source environment}

/-- `estimateOfLift`: a probability program lifted to grade `sfin` has the
program's law (`Meaning.lift` keeps its kernel), so an estimate of the
program's density estimates the lifted program's, with the same code. A
`Measure` program written `lift p`, such as a PMMH model's prior, reaches the
estimate rules through it. -/
@[macro_inline, template Rank.qualifiedGeneral, trust_claim] def estimateOfLift {program : context ⊢ Prob ty}
    {reference : Kernel source result.space}
    (estimate : ChurchDensityEstimateAnswer source environment result .prob program reference
      encoding) :
    ChurchDensityEstimateAnswer source environment result .sfin (.lift program) reference
      encoding where
  exhibit := estimate.exhibit
  ledger := estimate.ledger
  holds := ⟨estimate.target, estimate.witness, lawDenotation_lift estimate.denotation,
    estimate.satisfaction, estimate.realization⟩

end Lift

end RePPL.Ag.Templates
