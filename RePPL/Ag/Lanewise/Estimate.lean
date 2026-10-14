import RePPL.Ag.Lanewise.Product
import RePPL.Ag.Templates.Estimate
import RePPL.Ag.Templates.Requests
import Trust.Claim

/-! # Density estimates of a `vmap` lane by lane

A `vmap` runs its lanes independently, and its exact density is the product of
the lanes' densities against the product of the lanes' references
(`vmapDerivative`). Estimates compose the same way: an estimate unbiased for
each lane's density, drawn once per lane, multiplies to an estimate of the
`vmap`'s density, `∏ᵢ d̂ᵢ`. Its mean is the product of the lanes' means because
the lane draws are independent given the input: the estimator's law at a point
is the shaped product of the lanes' estimators there.

* `product_mean_at` is the n-ary unbiased-product law at one input, and
  `product_unbiased` states it as Problib's `UnbiasedEstimate`. Problib's
  `unbiased_density_product` is its binary case. The proof is the integral
  factorization `product_lintegral_at`, which reads the product certificate.
* `vmapDensityInterpretation_mean` reads the delivered code: the `vmap`'s
  density code, run on random lane code, has the product of the lane codes'
  means.
* `vmapEstimate` is the rule, registered at priority 1500. Its conclusion is a
  density estimate of `vmap values body` against `vmapReference`, the lane
  reference read at every lane, and its premise is the lane's estimate asked at
  `vmapEncode`, the body's environment at each parameter and lane. It delivers
  the code `vmapRealizer` delivers for an exact density: the lane's estimate
  code run at every lane, then multiplied with `reduce .prod`.

An exact density of the `vmap` wins at 2000 through `estimateOfDensity`
wherever its certificate states the goal's reference. No exact certificate
states `vmapReference`, which at Lebesgue measure is Lebesgue measure on
`ℝ^[n]` (`vmapReference_volume`), so this rule answers a goal against it.
-/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous RePPL.Ag.Templates

/-! ### Independent estimates multiply -/

section Product

variable {carrier : Type} {origin : Space carrier}

/-- A weight read in the extended reals is measurable. -/
private theorem weight_measurable :
    ENNRealMeasurable weightSpace (fun weight : NNReal => ENNReal.finite weight) :=
  finite_weight_measurable (MeasurableMap.identity weightSpace)

/-- The n-ary unbiased-product law at one input: lane estimates with means
`mᵢ` there, drawn independently, multiply to an estimate with mean `∏ᵢ mᵢ`.
`product` reads a table of weights as one weight, and `reads` says that weight
is the product of the table's entries. -/
@[trust_claim] theorem product_mean_at {grade : Grade} (shape : Shape)
    (lanes : Shape.Index shape → GradedKernel origin weightSpace grade)
    (mean : Shape.Index shape → ENNReal) (input : carrier)
    (product : (Shape.Index shape → NNReal) → NNReal)
    (productMeasurable :
      MeasurableMap (Space.pi fun _ : Shape.Index shape => weightSpace) weightSpace product)
    (reads : ∀ table, ENNReal.finite (product table) =
      Shape.fold ENNReal.mul ENNReal.one fun index => ENNReal.finite (table index))
    (unbiased : ∀ index, lintegral ((lanes index).kernel input)
      (fun weight => ENNReal.finite weight) = mean index) :
    lintegral (((GradedKernel.product shape lanes).kernel input).map product productMeasurable)
        (fun weight => ENNReal.finite weight) =
      Shape.fold ENNReal.mul ENNReal.one mean := by
  refine (lintegral_map _ _ _ weight_measurable).trans ?_
  refine (lintegral_congr _ reads).trans ?_
  refine (product_lintegral_at shape lanes (fun _ weight => ENNReal.finite weight)
    (fun _ => weight_measurable) input).trans ?_
  exact congrArg (Shape.fold ENNReal.mul ENNReal.one) (funext unbiased)

/-- The n-ary unbiased-product law: lane estimates, each unbiased for its own
mean and drawn independently given the input, multiply to an unbiased estimate
of the product of the means. -/
@[trust_claim] theorem product_unbiased (shape : Shape)
    (lanes : Shape.Index shape → GradedKernel origin weightSpace .prob)
    (mean : Shape.Index shape → carrier → ENNReal)
    (product : (Shape.Index shape → NNReal) → NNReal)
    (productMeasurable :
      MeasurableMap (Space.pi fun _ : Shape.Index shape => weightSpace) weightSpace product)
    (reads : ∀ table, ENNReal.finite (product table) =
      Shape.fold ENNReal.mul ENNReal.one fun index => ENNReal.finite (table index))
    (unbiased : ∀ index, UnbiasedEstimate (mean index) (lanes index).kernel) :
    UnbiasedEstimate (fun input => Shape.fold ENNReal.mul ENNReal.one fun index => mean index input)
      ((GradedKernel.product shape lanes).kernel.map product productMeasurable) where
  probability := fun input => by
    rw [Kernel.map_apply]
    exact ((GradedKernel.product shape lanes).probability rfl input).map _ _
  mean_eq := fun input => by
    rw [Kernel.map_apply]
    exact product_mean_at shape lanes (fun index => mean index input) input product
      productMeasurable reads fun index => (unbiased index).mean_eq input

end Product

/-! ### The delivered code's mean at a first-order interpretation -/

section FirstOrderCode

open RePPL.Ch.HigherOrder

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {argumentType : FirstOrder argument}
  {elementType : FirstOrder ty} {values : context ⊢ argument^shape} {pure : Pure values}

/-- One index of the density code is first-order interpretable when the lane
code is. -/
@[trust_claim] theorem vmapDensityEntry_firstOrder
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {inner : Code (ty :: argument :: context) .prob .nnreal}
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      .nnreal inner) :
    FirstOrderInterpretation (FirstOrderContext.cons (.index shape)
      (FirstOrderContext.cons (.tensor shape elementType) environment)) .nnreal
      (vmapDensityEntry values inner) :=
  FirstOrderInterpretation.bind
    (.ofInterpretation (Interpretation.ret _ (ValueMeasurable.tensorIndex
      (elementType := argumentType) (ValueMeasurable.rename valuesMeasurable _ beneathTwo)
      (ValueMeasurable.var _ .head))))
    (FirstOrderInterpretation.bind
      (.ofInterpretation (Interpretation.ret _ (ValueMeasurable.tensorIndex
        (elementType := elementType) (ValueMeasurable.var _ (.tail (.tail .head)))
        (ValueMeasurable.var _ (.tail .head)))))
      (innerMeaning.rename (Renaming.lift (Renaming.lift beneathTwo)) _))

/-- One index of the density code runs the lane code at that index's entries,
at any first-order interpretations of the two programs. -/
@[trust_claim] theorem vmapDensityEntry_kernel
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {inner : Code (ty :: argument :: context) .prob .nnreal}
    (entry : FirstOrderInterpretation (FirstOrderContext.cons (.index shape)
      (FirstOrderContext.cons (.tensor shape elementType) environment)) .nnreal
      (vmapDensityEntry values inner))
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      .nnreal inner)
    (index : Shape.Index shape) (point : Shape.Index shape → ty.denote base)
    (input : Env base context) :
    entry.kernel (index, (point, input)) =
      innerMeaning.kernel (point index, (values.eval base pure input index, input)) := by
  have renamed := innerMeaning.rename (Renaming.lift (Renaming.lift beneathTwo))
    (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType
      (FirstOrderContext.cons (.index shape)
        (FirstOrderContext.cons (.tensor shape elementType) environment))))
  refine (FirstOrderInterpretation.kernel_bind_dirac argumentType entry
    (Interpretation.ret _ (ValueMeasurable.tensorIndex (elementType := argumentType)
      (ValueMeasurable.rename valuesMeasurable _ beneathTwo) (ValueMeasurable.var _ .head)))
    (FirstOrderInterpretation.bind (.ofInterpretation (Interpretation.ret _
      (ValueMeasurable.tensorIndex (elementType := elementType)
        (ValueMeasurable.var _ (.tail (.tail .head))) (ValueMeasurable.var _ (.tail .head)))))
      renamed) rfl).trans ?_
  refine (FirstOrderInterpretation.kernel_bind_dirac elementType _
    (Interpretation.ret _ (ValueMeasurable.tensorIndex (elementType := elementType)
      (ValueMeasurable.var _ (.tail (.tail .head))) (ValueMeasurable.var _ (.tail .head))))
    renamed rfl).trans ?_
  refine (FirstOrderInterpretation.kernel_rename_apply renamed innerMeaning _).trans ?_
  rw [Renaming.eval_lift, Renaming.eval_lift, beneathTwo_eval]
  have read : ∀ renamedPure, Phrase.eval base
      (values.rename (beneathTwo (first := Ty.index shape) (second := Ty.tensor shape ty)))
      renamedPure ((index, (point, input)) : Env base (Ty.index shape :: Ty.tensor shape ty :: context)) =
      values.eval base pure input := by
    intro renamedPure
    rw [Phrase.eval_rename]
    simp only [JDen.comap, beneathTwo_eval]
  change innerMeaning.kernel (point index,
    ((values.rename (beneathTwo (first := Ty.index shape) (second := Ty.tensor shape ty))).eval
      base _ ((index, (point, input)) : Env base (Ty.index shape :: Ty.tensor shape ty :: context))
      index, input)) = _
  rw [read]

/-- The `vmap`'s density code, run on random lane code, has the product of the
lane code's means at the lanes' entries, at any first-order interpretations of
the two programs. -/
@[trust_claim] theorem vmapDensity_mean
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {inner : Code (ty :: argument :: context) .prob .nnreal}
    (delivered : FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor shape elementType) environment) .nnreal
      (vmapDensityCode values inner))
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      .nnreal inner)
    (point : Shape.Index shape → ty.denote base) (input : Env base context)
    (mean : Shape.Index shape → ENNReal)
    (entries : ∀ index, lintegral (innerMeaning.kernel (point index,
      (values.eval base pure input index, input))) (fun weight => ENNReal.finite weight) =
        mean index) :
    lintegral (delivered.kernel (point, input)) (fun weight => ENNReal.finite weight) =
      Shape.fold ENNReal.mul ENNReal.one mean := by
  obtain ⟨indexPure, _⟩ : ∃ indexPure, ValueMeasurable
      (FirstOrderContext.cons (.tensor shape elementType) environment)
      (.tensor shape (FirstOrder.index shape)) (.tabulate (.var .head)) indexPure :=
    ⟨_, ValueMeasurable.tabulate (ValueMeasurable.var _ .head)⟩
  obtain ⟨productPure, product⟩ : ∃ productPure, ValueMeasurable
      (FirstOrderContext.cons (.tensor shape FirstOrder.nnreal)
        (FirstOrderContext.cons (.tensor shape elementType) environment)) .nnreal
      (.reduce .prod .nnreal (.var .head)) productPure :=
    ⟨_, ValueMeasurable.reduce .prod .nnreal (ValueMeasurable.var _ .head)⟩
  have entry := vmapDensityEntry_firstOrder (argumentType := argumentType) (elementType := elementType)
      valuesMeasurable
    innerMeaning
  have mapped : FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor shape elementType) environment)
      (.tensor shape .nnreal) (.vmap (.tabulate (.var .head)) (vmapDensityEntry values inner)) :=
    .vmap (.index shape) indexPure entry
  have multiply : MeasurableMap (FirstOrder.tensor shape FirstOrder.nnreal).space
      FirstOrder.nnreal.space
      (fun table => Phrase.eval base _ productPure (table, (point, input))) :=
    MeasurableMap.comp product (Space.pair_measurable
    (MeasurableMap.identity (FirstOrder.tensor shape FirstOrder.nnreal).space)
    (MeasurableMap.constant (FirstOrder.tensor shape FirstOrder.nnreal).space
      (FirstOrderContext.cons (.tensor shape elementType) environment).space (point, input)))
  have law := (FirstOrderInterpretation.kernel_bind_ret (.tensor shape .nnreal) productPure
    delivered (point, input) multiply).trans
    (congrArg (fun measure => Measure.map measure _ multiply)
      (vmap_kernel_lanes (.index shape) indexPure mapped entry (point, input)))
  refine (congrArg (fun measure => lintegral measure (fun weight => ENNReal.finite weight))
    law).trans ?_
  refine product_mean_at shape (firstOrderLanes
    (environment := FirstOrderContext.cons (.tensor shape elementType) environment)
    (.index shape) indexPure entry) mean (point, input) _ _ (fun table => ?_) (fun index => ?_)
  · change ENNReal.finite ((Shape.enumerate shape).foldr
      (fun index total => base.nnrealMul (table index) total) (base.nnrealLiteral 1)) = _
    exact finite_fold table _
  · exact (congrArg (fun measure => lintegral measure (fun weight => ENNReal.finite weight))
      (vmapDensityEntry_kernel (argumentType := argumentType) (elementType := elementType)
        valuesMeasurable entry innerMeaning index point input)).trans
        (entries index)

/-- The density code is first-order interpretable when the lane code is: each
index's reading is built from the lane code's, and the index table and the
product are fixed pure values. -/
@[trust_claim] theorem vmapDensity_firstOrder
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {inner : Code (ty :: argument :: context) .prob .nnreal}
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      .nnreal inner) :
    FirstOrderInterpretation (FirstOrderContext.cons (.tensor shape elementType) environment)
      .nnreal (vmapDensityCode values inner) :=
  FirstOrderInterpretation.bind
    (FirstOrderInterpretation.vmap (.index shape)
      (show ∃ indexPure, ValueMeasurable
          (FirstOrderContext.cons (.tensor shape elementType) environment)
          (.tensor shape (FirstOrder.index shape)) (.tabulate (.var .head)) indexPure from
        ⟨_, ValueMeasurable.tabulate (ValueMeasurable.var _ .head)⟩).choose
      (vmapDensityEntry_firstOrder (argumentType := argumentType) (elementType := elementType)
      valuesMeasurable innerMeaning))
    (.ofInterpretation (Interpretation.ret _ (ValueMeasurable.reduce .prod .nnreal
      (elementType := FirstOrder.nnreal) (ValueMeasurable.var _ .head))))

/-- The density code read first-order from the lane code's reading has the
product of the lane code's means at the lanes' entries. -/
@[trust_claim] theorem vmapDensity_delivers
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {inner : Code (ty :: argument :: context) .prob .nnreal}
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      .nnreal inner)
    (point : Shape.Index shape → ty.denote base) (input : Env base context)
    (mean : Shape.Index shape → ENNReal)
    (entries : ∀ index, lintegral (innerMeaning.kernel (point index,
      (values.eval base pure input index, input))) (fun weight => ENNReal.finite weight) =
        mean index) :
    lintegral ((vmapDensity_firstOrder (argumentType := argumentType)
        (elementType := elementType) valuesMeasurable innerMeaning).kernel (point, input)) (fun weight => ENNReal.finite weight) =
      Shape.fold ENNReal.mul ENNReal.one mean :=
  vmapDensity_mean (argumentType := argumentType) (elementType := elementType) valuesMeasurable _
    innerMeaning point input mean entries

end FirstOrderCode

/-! ### The delivered code's mean -/

section Code

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {argumentType : FirstOrder argument}
  {elementType : FirstOrder ty} {values : context ⊢ argument^shape} {pure : Pure values}

/-- The `vmap`'s density code, run on random lane code, has the product of the
lane code's means at the lanes' entries. -/
@[trust_claim] theorem vmapDensityInterpretation_mean
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    {inner : Code (ty :: argument :: context) .prob .nnreal}
    (innerInterpretation : Interpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      .nnreal inner)
    (point : Shape.Index shape → ty.denote base) (input : Env base context)
    (mean : Shape.Index shape → ENNReal)
    (entries : ∀ index, lintegral (⟦innerInterpretation⟧ (point index,
      (values.eval base pure input index, input))) (fun weight => ENNReal.finite weight) =
        mean index) :
    lintegral (⟦vmapDensityInterpretation (environment := environment)
        (argumentType := argumentType) (elementType := elementType) valuesMeasurable
        innerInterpretation⟧ (point, input)) (fun weight => ENNReal.finite weight) =
      Shape.fold ENNReal.mul ENNReal.one mean := by
  have law := vmapDensity_mean (argumentType := argumentType) (elementType := elementType)
    valuesMeasurable
    (.ofInterpretation (vmapDensityInterpretation (environment := environment)
      (argumentType := argumentType) (elementType := elementType) valuesMeasurable
      innerInterpretation))
    (.ofInterpretation innerInterpretation) point input mean fun index => by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact entries index
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

end Code

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The density-estimate rule for `vmap`: an estimate unbiased for the body's
density at every parameter and lane, against a lane reference, gives an
estimate of the `vmap`'s density against that reference read at every lane
(`vmapReference`).
The exhibit runs the lane's estimate code at every lane and multiplies the
results. The interpretation supplies the mapped tensor's type, purity and
measurability, which the lane's encoding reads. The lane answer's ledger is the
rule's. -/
@[macro_inline, template Rank.qualifiedComposite, trust_claim] def vmapEstimate {encoding : Encoding source environment}
    {grade : Grade} {values : context ⊢ argument^shape} {body : Code (argument :: context) grade ty}
    {reference : Kernel (Space.product source (Space.discrete (Shape.Index shape))) result.space}
    [finite : SFiniteKernel reference]
    (interpretation : Interpretation environment (.tensor shape result) (.vmap values body))
    (lane : ChurchDensityEstimateAnswer (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons interpretation.vmap_argument environment) result grade body reference
      (Encoding.ofPair (vmapEncode values encoding.encode (pure := interpretation.vmap_pure))
        (vmapEncode_measurable interpretation.vmap_argument interpretation.vmap_measurable
          encoding.measurable))) :
    ChurchDensityEstimateAnswer source environment (.tensor shape result) grade (.vmap values body)
      (vmapReference shape reference finite.sfinite) encoding where
  exhibit := vmapDensityCode values lane.exhibit
  ledger := lane.ledger
  holds := by
    obtain ⟨bodyInterpretation⟩ := interpretation.vmap_body
    obtain ⟨_, ⟨exact, ⟨exactMeasurable, isDensity⟩, unbiased⟩,
      ⟨laneInterpretation, laneLaw⟩⟩ := law_holds lane bodyInterpretation
    subst laneLaw
    let estimate := vmapDensityInterpretation (environment := environment)
      (argumentType := interpretation.vmap_argument) (elementType := result)
      interpretation.vmap_measurable laneInterpretation
    let derivative := vmapDerivative interpretation bodyInterpretation encoding.encode
      encoding.measurable finite.sfinite ⟨exact, exactMeasurable, isDensity⟩
    apply law_holds_of interpretation
    refine ⟨
      ⟦estimate⟧.precomp (Encoding.extend (.tensor shape result) (inner := encoding)).encode
        (Encoding.extend (.tensor shape result) (inner := encoding)).measurable,
      ⟨derivative.density, ⟨derivative.density_measurable, fun input => ?_⟩,
        fun pair => ?_, fun pair => ?_⟩,
      ⟨estimate, rfl⟩⟩
    · exact derivative.reconstruct input
    · rw [Kernel.precomp_apply]
      exact estimate.probability _
    · rw [Kernel.precomp_apply]
      exact vmapDensityInterpretation_mean interpretation.vmap_measurable laneInterpretation
        pair.2 (encoding.encode pair.1) (fun index => exact (pair.1, index) (pair.2 index))
        fun index => unbiased.mean_eq ((pair.1, index), pair.2 index)

end Answer

end RePPL.Ag.Lanewise
