module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Space.Tensor.Mass
public import RePPL.Inference.Density.Lanewise.Product
public import RePPL.Inference.Weighted.Estimators.Estimate
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Weighted.Lanewise
import Probability.Inference.Density
import RePPL.Inference.Core.Rules
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

/-! # Density estimates of a `vmap` lane by lane

A `vmap` runs its lanes independently, and its exact density is the product of
the lanes' densities against the product of the lanes' references
(`vmapDerivative`). Estimates compose the same way: an estimate unbiased for
each lane's density, drawn once per lane, multiplies to an estimate of the
`vmap`'s density, `∏ᵢ d̂ᵢ`. Its mean is the product of the lanes' means because
the lane draws are independent given the input: the estimator's law at a point
is the shaped product of the lanes' estimators there.

* `product_mean_at` is the n-ary unbiased-product law at one input, and
  `product_unbiased` states it as Probability's `UnbiasedEstimate`. Probability's
  `unbiased_density_product` is its binary case. The proof is the integral
  factorization `product_lintegral_at`, which reads the product certificate.
* `vmapDensity_mean` reads the delivered code: the `vmap`'s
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

namespace RePPL.Inference.Weighted.Estimators.Lanewise

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Weighted.Estimate RePPL.Inference.Exact.Encoded RePPL.Inference.Core RePPL.Inference.Weighted.Answer

/-! ### Independent estimates multiply -/

section Product

variable {carrier : Type} {origin : Space carrier}

/-- The n-ary unbiased-product law at one input: lane estimates with means
`mᵢ` there, drawn independently, multiply to an estimate with mean `∏ᵢ mᵢ`.
`product` reads a table of weights as one weight, and `reads` says that weight
is the product of the table's entries. -/
@[trust_claim] theorem product_mean_at {grade : Grade} (shape : Shape)
    (lanes : Shape.Index shape → GradedKernel origin nonnegativeBorel grade)
    (mean : Shape.Index shape → ENNReal) (input : carrier)
    (product : (Shape.Index shape → NNReal) → NNReal)
    (productMeasurable : MeasurableMap (Space.pi fun _ : Shape.Index shape => nonnegativeBorel)
      nonnegativeBorel product)
    (reads : ∀ table,
      ENNReal.finite (product table) = Shape.fold ENNReal.mul ENNReal.one fun index =>
        ENNReal.finite (table index))
    (unbiased : ∀ index,
      lintegral ((lanes index).kernel input) (fun weight => ENNReal.finite weight) = mean index) :
    lintegral (((GradedKernel.product shape lanes).kernel input).map product productMeasurable)
        (fun weight => ENNReal.finite weight) = Shape.fold ENNReal.mul ENNReal.one mean := by
  refine (lintegral_map _ _ _ Probability.Inference.weight_value_measurable).trans ?_
  refine (lintegral_congr _ reads).trans ?_
  refine (Density.Lanewise.Product.product_lintegral_at shape lanes (fun _ weight => ENNReal.finite weight)
      (fun _ => Probability.Inference.weight_value_measurable) input).trans
    ?_
  exact congrArg (Shape.fold ENNReal.mul ENNReal.one) (funext unbiased)

/-- The n-ary unbiased-product law: lane estimates, each unbiased for its own
mean and drawn independently given the input, multiply to an unbiased estimate
of the product of the means. -/
@[trust_claim] theorem product_unbiased (shape : Shape)
    (lanes : Shape.Index shape → GradedKernel origin nonnegativeBorel .prob)
    (mean : Shape.Index shape → carrier → ENNReal) (product : (Shape.Index shape → NNReal) → NNReal)
    (productMeasurable : MeasurableMap (Space.pi fun _ : Shape.Index shape => nonnegativeBorel)
      nonnegativeBorel product)
    (reads : ∀ table,
      ENNReal.finite (product table) = Shape.fold ENNReal.mul ENNReal.one fun index =>
        ENNReal.finite (table index))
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

open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context} {argumentType : FirstOrder argument}
  {elementType : FirstOrder ty} {values : context ⊢ argument^shape} {pure : Pure values}

/-- `vmapDensity_mean` at safe readings of the two programs. -/
@[trust_claim] theorem vmapDensity_mean (pure : Pure values)
    {inner : Code (ty :: argument :: context) .prob (.real .nonneg)}
    (delivered : FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor shape elementType) environment) (.real .nonneg)
      (vmapDensityCode values inner))
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) inner)
    (point : Shape.Index shape → ty.denote base) (input : Env base context)
    (mean : Shape.Index shape → ENNReal)
    (entries : ∀ index,
      lintegral (innerMeaning.kernel (point index, (values.eval base pure input index, input)))
          (fun weight => ENNReal.finite (weight)) = mean index) :
    lintegral (delivered.kernel (point, input)) (fun weight => ENNReal.finite (weight)) =
      Shape.fold ENNReal.mul ENNReal.one mean := by
  obtain ⟨indexPure, _⟩ : ∃ indexPure, ValueMeasurable
      (FirstOrderContext.cons (.tensor shape elementType) environment)
      (.tensor shape (FirstOrder.index shape)) (.tabulate (.var .head)) indexPure :=
    ⟨_, ValueMeasurable.tabulate (ValueMeasurable.var _ .head)⟩
  obtain ⟨productPure, product⟩ : ∃ productPure, ValueMeasurable
      (FirstOrderContext.cons (.tensor shape (FirstOrder.real .nonneg))
        (FirstOrderContext.cons (.tensor shape elementType) environment)) (.real .nonneg)
      (.reduce .prod (.real .nonneg rfl) (.var .head)) productPure :=
    ⟨_, ValueMeasurable.reduce .prod (.real .nonneg rfl) (ValueMeasurable.var _ .head)⟩
  have entry := vmapEntryInterpretation (environment := environment) (argumentType := argumentType)
    (elementType := elementType) pure innerMeaning
  have mapped : FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor shape elementType) environment)
      (.tensor shape (.real .nonneg))
      (.vmap (.tabulate (.var .head)) (vmapDensityEntry values inner)) :=
    .vmap (.index shape) indexPure entry
  have multiply : MeasurableMap (FirstOrder.tensor shape (FirstOrder.real .nonneg)).space
      (FirstOrder.real .nonneg).space
      (fun table => Phrase.eval base _ productPure (table, (point, input))) :=
    MeasurableMap.comp product
      (Space.pair_measurable
        (MeasurableMap.identity (FirstOrder.tensor shape (FirstOrder.real .nonneg)).space)
        (MeasurableMap.constant (FirstOrder.tensor shape (FirstOrder.real .nonneg)).space
          (FirstOrderContext.cons (.tensor shape elementType) environment).space (point, input)))
  have law :=
    (FirstOrderInterpretation.kernel_bind_ret (.tensor shape (.real .nonneg)) productPure delivered
        (FirstOrderInterpretation.ret productPure) (point, input) multiply).trans
      (congrArg (fun measure => Measure.map measure _ multiply)
        (Density.Lanewise.Product.vmap_kernel_lanes (.index shape) indexPure mapped entry (point, input)))
  have key := product_mean_at shape
    (fun index =>
      (Density.Lanewise.Product.firstOrderLanes
        (environment := FirstOrderContext.cons (.tensor shape elementType) environment)
        (.index shape) indexPure (FirstOrderInterpretation.vmap_values_safe mapped.safe) entry
        index))
    mean (point, input) _ multiply (fun table => ?_) (fun index => ?_)
  · exact (congrArg (fun measure => lintegral measure ENNReal.finite) law).trans key
  · simp only [phrase_eval, Var.get]
    change ENNReal.finite ((Shape.enumerate shape).foldr
      (fun index total => NNReal.mul (table index) total) (NNReal.ofRat 1 (by decide))) = _
    exact Density.Lanewise.Product.finite_fold table _
  · refine Eq.trans ?_
      ((congrArg (fun measure => lintegral measure (fun weight => ENNReal.finite (weight)))
          (vmapEntryInterpretation_apply (environment := environment) (argumentType := argumentType)
            (elementType := elementType) pure innerMeaning index point input)).trans
        (entries index))
    simp only [Density.Lanewise.Product.firstOrderLanes, phrase_eval, Var.get] <;> rfl

/-- `vmapDensity_delivers` at a safe reading of the lane code. -/
@[trust_claim] theorem vmapDensity_delivers (pure : Pure values)
    {inner : Code (ty :: argument :: context) .prob (.real .nonneg)}
    (innerMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons elementType (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) inner)
    (point : Shape.Index shape → ty.denote base) (input : Env base context)
    (mean : Shape.Index shape → ENNReal)
    (entries : ∀ index,
      lintegral (innerMeaning.kernel (point index, (values.eval base pure input index, input)))
          (fun weight => ENNReal.finite (weight)) = mean index) :
    lintegral
        ((vmapDensityInterpretation (environment := environment) (argumentType := argumentType)
            (elementType := elementType) pure innerMeaning).kernel
          (point, input))
        (fun weight => ENNReal.finite (weight)) = Shape.fold ENNReal.mul ENNReal.one mean :=
  vmapDensity_mean (environment := environment) (argumentType := argumentType)
    (elementType := elementType) pure _ innerMeaning point input mean entries

end FirstOrderCode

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
measurability, which the lane's encoding reads. -/
@[macro_inline, algorithm Core.Rules.Rank.qualifiedComposite, trust_claim] def vmapEstimate
    {encoding : Encoding source environment} {grade : Grade} {values : context ⊢ argument^shape}
    {body : Code (argument :: context) grade ty}
    {reference : Kernel (Space.product source (Space.discrete (Shape.Index shape))) result.space}
    [finite : SFiniteKernel reference] (argumentType : FirstOrder argument) {pure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.tensor shape result) (.vmap values body))
    (lane : ChurchDensityEstimateAnswer (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment) result grade body reference
      (Encoding.ofPair (vmapEncode values encoding.encode (pure := pure))
        (vmapEncode_measurable argumentType valuesMeasurable encoding.measurable))) :
    ChurchDensityEstimateAnswer source environment (.tensor shape result) grade (.vmap values body)
      (vmapReference shape reference finite.sfinite) encoding where
  exhibit := vmapDensityCode values lane.exhibit
  holds := by
    obtain ⟨bodyReading, _, ⟨exact, ⟨exactMeasurable, isDensity⟩, unbiased⟩, realized⟩ :=
      Exact.Plan.law_view lane
    obtain ⟨laneReading, laneLaw⟩ := realized
    subst laneLaw
    let estimate := vmapDensityInterpretation (environment := environment)
      (argumentType := argumentType) (elementType := result) pure laneReading
    let derivative := vmapDerivative argumentType valuesMeasurable interpretation bodyReading
      encoding.encode encoding.measurable finite.sfinite ⟨exact, exactMeasurable, isDensity⟩
    refine Exact.Plan.law_view_of interpretation
      ⟨(estimate.kernel).precomp (Encoding.extend (.tensor shape result) (inner := encoding)).encode
          (Encoding.extend (.tensor shape result) (inner := encoding)).measurable,
        ⟨derivative.density, ⟨derivative.density_measurable, fun input => ?_⟩, fun pair => ?_,
          fun pair => ?_⟩,
        estimate, rfl⟩
    · exact derivative.reconstruct input
    · rw [Kernel.precomp_apply]
      exact (estimate.kernel_isProbability _)
    · rw [Kernel.precomp_apply]
      exact vmapDensity_mean (environment := environment) (argumentType := argumentType)
        (elementType := result) pure estimate laneReading pair.2 (encoding.encode pair.1)
        (fun index => exact (pair.1, index) (pair.2 index)) fun index => by
          have lane := unbiased.mean_eq ((pair.1, index), pair.2 index)
          exact lane

end Answer

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- The product of two reweighted s-finite QBS laws is the product law
reweighted by the product of their densities. -/
@[trust_claim] theorem product_weight_pair {left right : Core.Law.QSpace}
    (d1 : Hom left SFinite.weightSpace) (d2 : Hom right SFinite.weightSpace)
    (l1 : SFinite.Law left) (l2 : SFinite.Law right) :
    SFinite.product left right (SFinite.weight d1 l1, SFinite.weight d2 l2) =
      SFinite.weight
        (Hom.comp SFinite.weightMul (QuasiBorel.Space.productMap d1 d2))
        (SFinite.product left right (l1, l2)) := by
  rw [SFinite.weight_apply d1 l1, SFinite.weight_apply d2 l2, SFinite.product_bind_pair,
    SFinite.weight_apply]
  refine congrArg (SFinite.bind (SFinite.product left right (l1, l2))) (Hom.ext fun pair => ?_)
  change SFinite.product left right
      (SFinite.scale left (d1 pair.1, SFinite.pure left pair.1),
        SFinite.scale right (d2 pair.2, SFinite.pure right pair.2)) =
    SFinite.scale (QuasiBorel.Space.product left right)
      (ENNReal.mul (d1 pair.1) (d2 pair.2),
        SFinite.pure (QuasiBorel.Space.product left right) pair)
  rw [Ch.Meaning.Space.Tensor.Laws.product_scale_left,
    Ch.Meaning.Space.Tensor.Laws.product_scale_right, SFinite.scale_scale, SFinite.product_pure]
  rfl

/-- Product of coordinate weights over `Fin count` as a QBS morphism. -/
noncomputable def finFoldWeight {sp : Core.Law.QSpace} :
    (count : Nat) → (Fin count → Hom sp SFinite.weightSpace) →
      Hom (QuasiBorel.Space.pi fun _ : Fin count => sp) SFinite.weightSpace
  | 0, _ => Hom.constant _ SFinite.weightSpace ENNReal.one
  | n + 1, ds =>
      Hom.comp SFinite.weightMul
        (QuasiBorel.Space.pair
          (Hom.comp (ds 0) (QuasiBorel.Space.project _ 0))
          (Hom.comp (finFoldWeight n (fun i => ds i.succ))
            (QuasiBorel.Space.tuple fun (i : Fin n) => QuasiBorel.Space.project _ i.succ)))

@[trust_claim] theorem finFoldWeight_apply {sp : Core.Law.QSpace} :
    (count : Nat) → (ds : Fin count → Hom sp SFinite.weightSpace) →
      (t : Fin count → sp.Carrier) →
      finFoldWeight count ds t =
        (List.finRange count).foldr (fun i acc => ENNReal.mul (ds i (t i)) acc) ENNReal.one
  | 0, _, _ => rfl
  | n + 1, ds, t => by
      change ENNReal.mul (ds 0 (t 0)) (finFoldWeight n (fun i => ds i.succ) (fun i => t i.succ)) = _
      rw [finFoldWeight_apply n (fun i => ds i.succ) (fun i => t i.succ),
        List.finRange_succ, List.foldr_cons, List.foldr_map]

/-- A finite sequence of reweighted s-finite QBS laws is the sequence law
reweighted by the product of their coordinate densities. -/
@[trust_claim] theorem sequence_weight {domain sp : Core.Law.QSpace} :
    (count : Nat) →
      (dens : Fin count → Hom sp SFinite.weightSpace) →
      (laws : Fin count → Hom domain (SFinite.object sp)) →
      (point : domain.Carrier) →
      SFinite.sequence count (fun i => Hom.comp (SFinite.weight (dens i)) (laws i)) point =
        SFinite.weight (finFoldWeight count dens) (SFinite.sequence count laws point)
  | 0, _, _, _ => by
      rw [SFinite.sequence_zero, SFinite.sequence_zero, finFoldWeight, SFinite.weight_const,
        SFinite.scale_one]
  | count + 1, dens, laws, point => by
      rw [SFinite.sequence_succ, SFinite.sequence_succ]
      change SFinite.map (SFinite.cons sp count) (SFinite.product sp _
          (SFinite.weight (dens 0) (laws 0 point),
            SFinite.sequence count (fun i => Hom.comp (SFinite.weight (dens i.succ)) (laws i.succ))
              point)) = _
      rw [sequence_weight count (fun i => dens i.succ) (fun i => laws i.succ) point,
        product_weight_pair]
      refine Eq.trans ?_
        (SFinite.weight_natural (SFinite.cons sp count) (finFoldWeight (count + 1) dens)
          (SFinite.product sp (QuasiBorel.Space.pi fun _ : Fin count => sp)
            (laws 0 point, SFinite.sequence count (fun i => laws i.succ) point)))
      refine congrArg (SFinite.map (SFinite.cons sp count)) ?_
      refine congrArg (fun d => SFinite.weight d _) (Hom.ext fun pair => ?_)
      rfl

/-- The shaped product of reweighted s-finite QBS laws is the shaped product
reweighted by the product of the lane densities. -/
@[trust_claim] theorem tensor_product_weight {parameter domain : Core.Law.QSpace}
    (shape : Shape) (dens : Shape.Index shape → Hom domain SFinite.weightSpace)
    (laws : Shape.Index shape → Hom parameter (SFinite.object domain))
    (point : parameter.Carrier) :
    Ch.Meaning.Space.Tensor.Laws.product .sfin shape
        (fun idx => Hom.comp (SFinite.weight (dens idx)) (laws idx)) point =
      SFinite.weight
        (Hom.comp (finFoldWeight (Shape.size shape) (fun place => dens (Shape.unposition shape place)))
          (QuasiBorel.Space.tuple fun place =>
            QuasiBorel.Space.project (fun _ : Shape.Index shape => domain)
              (Shape.unposition shape place)))
        (Ch.Meaning.Space.Tensor.Laws.product .sfin shape laws point) := by
  rw [Ch.Meaning.Space.Tensor.Laws.product_flat, Ch.Meaning.Space.Tensor.Laws.product_flat]
  change SFinite.map (Ch.Meaning.Space.Tensor.Laws.readPositions shape domain)
      (SFinite.sequence (Shape.size shape)
        (fun place => Hom.comp (SFinite.weight (dens (Shape.unposition shape place)))
          (laws (Shape.unposition shape place))) point) = _
  rw [sequence_weight]
  refine Eq.trans ?_
    (SFinite.weight_natural (Ch.Meaning.Space.Tensor.Laws.readPositions shape domain) _ _)
  refine congrArg (SFinite.map (Ch.Meaning.Space.Tensor.Laws.readPositions shape domain)) ?_
  refine congrArg (fun d => SFinite.weight d _) (Hom.ext fun tuple => ?_)
  change finFoldWeight _ _ tuple =
    finFoldWeight _ _ (fun place =>
      tuple (Shape.position shape (Shape.unposition shape place)))
  erw [finFoldWeight_apply, finFoldWeight_apply]
  refine congrArg (fun f => (List.finRange _).foldr f ENNReal.one) ?_
  funext place acc
  rw [Shape.position_unposition]

/-- Reference law for `vmap` at the QBS law: the shaped product of lane
references mapped into the tensor space. -/
noncomputable def vmapReferenceAt {X : Core.Law.QSpace} (shape : Shape) (ty : Ty)
    (reference : X.Carrier → Shape.Index shape → SFinite.Law (space ty))
    (x : X.Carrier) : SFinite.Law (space (.tensor shape ty)) :=
  SFinite.map (Ch.Meaning.Space.Tensor.ofEntries shape ty)
    (Ch.Meaning.Space.Tensor.Laws.product .sfin shape
      (fun idx => Hom.constant (QuasiBorel.Space.terminal SFinite.realSource)
        (SFinite.object (space ty)) (reference x idx)) ())

/-- Product of `Shape.fold` of lane weights at each point of a tensor space, as
a QBS morphism into `SFinite.weightSpace`. -/
noncomputable def tensorFoldWeight {X : Core.Law.QSpace} (shape : Shape) (ty : Ty)
    (laneDens : Hom (QuasiBorel.Space.product (space ty)
      (QuasiBorel.Space.product X (space (.index shape)))) SFinite.weightSpace) :
    Hom (QuasiBorel.Space.product (space (.tensor shape ty)) X) SFinite.weightSpace :=
  Hom.comp (finFoldWeight (Shape.size shape) (fun _ => Hom.identity SFinite.weightSpace))
    (QuasiBorel.Space.tuple fun place =>
      Hom.comp laneDens
        (QuasiBorel.Space.pair
          (Hom.comp
            (QuasiBorel.Space.evaluate (space (.index shape)) (space ty))
            (QuasiBorel.Space.pair (QuasiBorel.Space.first (space (.tensor shape ty)) X)
              (Hom.constant _ (space (.index shape)) (Shape.unposition shape place))))
          (QuasiBorel.Space.pair
            (QuasiBorel.Space.second (space (.tensor shape ty)) X)
            (Hom.constant _ (space (.index shape)) (Shape.unposition shape place)))))

private theorem tensorFoldWeight_apply {X : Core.Law.QSpace} (shape : Shape) (ty : Ty)
    (laneDens : Hom (QuasiBorel.Space.product (space ty)
      (QuasiBorel.Space.product X (space (.index shape)))) SFinite.weightSpace)
    (point : (space (.tensor shape ty)).Carrier) (x : X.Carrier) :
    tensorFoldWeight shape ty laneDens (point, x) =
      Shape.fold ENNReal.mul ENNReal.one fun idx => laneDens (point idx, (x, idx)) := by
  unfold tensorFoldWeight
  change finFoldWeight (Shape.size shape) (fun _ => Hom.identity SFinite.weightSpace)
      (fun place => laneDens (point (Shape.unposition shape place), (x, Shape.unposition shape place))) = _
  rw [finFoldWeight_apply]
  show _ = (Shape.enumerate shape).foldr (fun idx acc => ENNReal.mul (laneDens (point idx, (x, idx))) acc)
      ENNReal.one
  rw [Shape.enumerate_positions,
    ← show (List.finRange (Shape.size shape)).map (Shape.unposition shape) =
      List.ofFn (Shape.unposition shape) from List.map_ofFn,
    List.foldr_map]
  rfl

/-- Law-level density-estimate rule for `vmap` at arbitrary QBS encoding,
argument type, and result type (zero `FirstOrder` premises). -/
@[macro_inline, algorithm Core.Rules.Rank.qualifiedComposite, trust_claim] def vmapEstimateAt {X : Core.Law.QSpace} {context : Ctx}
    {shape : Shape} {argument ty : Ty} {grade : Grade}
    {encode : Hom X (environment context)}
    {values : context ⊢ argument^shape} (valuesSafe : Safe values Measure.Set.univ)
    {body : Code (argument :: context) grade ty}
    {reference : X.Carrier → Shape.Index shape → SFinite.Law (space ty)}
    (lane : Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt
        (Weighted.Lanewise.laneEncoding valuesSafe encode) ty
        fun p => reference p.1 p.2)
      body) :
    Core.Law.LawAnswer
      (Weighted.Estimate.densityEstimateAt encode (.tensor shape ty)
        (vmapReferenceAt shape ty reference))
      (.vmap values body) where
  exhibit := vmapDensityCode values lane.exhibit
  holds := by
    obtain ⟨bodyTarget, laneEst, ⟨bodySafe, hBodyDen⟩, ⟨laneDens, laneSat, laneUnbiased⟩,
      laneCodeSafe, laneCodeReal⟩ := lane.holds
    let laneW : Hom (QuasiBorel.Space.product (space ty)
        (QuasiBorel.Space.product X (space (.index shape)))) SFinite.weightSpace := laneDens
    let vmapSafe : Safe (.vmap values body) Measure.Set.univ :=
      Safe.vmap valuesSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    let entrySafe : Safe (vmapDensityEntry values lane.exhibit) Measure.Set.univ :=
      Safe.bind (Safe.ret (Safe.tensorIndex (Safe.rename values beneathTwo valuesSafe) (Safe.var .head)))
        (Safe.bind (Safe.ret (Safe.tensorIndex (Safe.var (.tail (.tail .head))) (Safe.var (.tail .head))))
          (Safe.rename lane.exhibit (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift beneathTwo))
            laneCodeSafe))
    let tabIdxSafe : Safe (.tabulate (.var .head) :
        Val (.tensor shape ty :: context) (.tensor shape (.index shape))) Measure.Set.univ :=
      Safe.tabulate (Safe.var .head)
    let vmapCodeSafe : Safe (.vmap (.tabulate (.var .head)) (vmapDensityEntry values lane.exhibit))
        Measure.Set.univ :=
      Safe.vmap tabIdxSafe (Safe.safe_restrict _ (fun _ _ => trivial) entrySafe)
    let prodRetSafe : Safe (.ret (.reduce .prod (.real .nonneg rfl) (.var .head)) :
        Code (.tensor shape (.real .nonneg) :: .tensor shape ty :: context) .prob (.real .nonneg))
        Measure.Set.univ :=
      Safe.ret (Safe.reduce .prod (.real .nonneg rfl) (Safe.var .head))
    let codeSafe : Safe (vmapDensityCode values lane.exhibit) Measure.Set.univ :=
      Safe.bind vmapCodeSafe prodRetSafe
    let estHom : Hom (QuasiBorel.Space.product (space (.tensor shape ty)) X)
        (Probability.object (space (.real .nonneg))) :=
      Hom.comp (meaning (vmapDensityCode values lane.exhibit) codeSafe)
        (QuasiBorel.Space.productMap (Hom.identity (space (.tensor shape ty))) encode)
    let witness : Hom (QuasiBorel.Space.product (space (.tensor shape ty)) X)
        SFinite.weightSpace :=
      tensorFoldWeight shape ty laneW
    refine ⟨Hom.comp (Laws.embed grade (space (.tensor shape ty)))
        (meaning (.vmap values body) vmapSafe),
      estHom, Core.Law.lawDenotation _ vmapSafe, ⟨witness, fun x => ?_, fun x point => ?_⟩,
      codeSafe, fun _ _ => rfl⟩
    · change Laws.embed grade (space (.tensor shape ty))
          (meaning (.vmap values body) vmapSafe (encode x)) =
        SFinite.weight (Density.Law.sectionWeight witness x) (vmapReferenceAt shape ty reference x)
      erw [Safe.Values.vmap_apply values body vmapSafe valuesSafe bodySafe (encode x),
        Ch.Meaning.Space.Laws.embed_map grade (Ch.Meaning.Space.Tensor.ofEntries shape ty),
        Ch.Meaning.Space.Laws.embed_product grade shape]
      have hLaneEq :
          Ch.Meaning.Space.Tensor.Laws.product .sfin shape
              (fun idx => Hom.comp (Laws.embed grade (space ty))
                (Ch.Meaning.Space.Tensor.vmapFactor (meaning values valuesSafe)
                  (meaning body bodySafe) idx))
              (encode x) =
            Ch.Meaning.Space.Tensor.Laws.product .sfin shape
              (fun idx => Hom.comp (SFinite.weight (Density.Law.sectionWeight laneW (x, idx)))
                (Hom.constant (QuasiBorel.Space.terminal SFinite.realSource)
                  (SFinite.object (space ty)) (reference x idx))) () := by
        refine Ch.Meaning.Space.Tensor.Laws.product_congr_at .sfin shape _ _ fun idx => ?_
        have hSat := laneSat (x, idx)
        rw [hBodyDen] at hSat
        exact hSat
      rw [hLaneEq, tensor_product_weight]
      unfold vmapReferenceAt
      refine Eq.trans ?_
        (SFinite.weight_natural (Ch.Meaning.Space.Tensor.ofEntries shape ty)
          (Density.Law.sectionWeight witness x) _)
      refine congrArg (SFinite.map (Ch.Meaning.Space.Tensor.ofEntries shape ty)) ?_
      refine congrArg (fun d => SFinite.weight d _) (Hom.ext fun tuple => ?_)
      change finFoldWeight _ _ (fun place => tuple (Shape.unposition shape place)) =
        witness (Ch.Meaning.Space.Tensor.ofEntries shape ty tuple, x)
      rw [finFoldWeight_apply, tensorFoldWeight_apply]
      show _ = (Shape.enumerate shape).foldr (fun idx acc => ENNReal.mul (laneW (tuple idx, (x, idx))) acc)
          ENNReal.one
      rw [Shape.enumerate_positions,
        ← show (List.finRange (Shape.size shape)).map (Shape.unposition shape) =
          List.ofFn (Shape.unposition shape) from List.map_ofFn,
        List.foldr_map]
      rfl
    · have hFinMeas : ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
        SFinite.weight_measurable finiteWeight
      change Measure.lintegral
          (Laws.embed .prob (space (.real .nonneg))
            (meaning (vmapDensityCode values lane.exhibit) codeSafe (point, encode x))).val
          ENNReal.finite =
        witness (point, x)
      rw [tensorFoldWeight_apply]
      unfold vmapDensityCode
      erw [bind_embed_everywhere _ _ codeSafe vmapCodeSafe prodRetSafe (point, encode x),
        Safe.Values.vmap_apply _ _ vmapCodeSafe tabIdxSafe entrySafe (point, encode x),
        Ch.Meaning.Space.Laws.embed_map .prob (Ch.Meaning.Space.Tensor.ofEntries shape (.real .nonneg)),
        Ch.Meaning.Space.Laws.embed_product .prob shape,
        SFinite.bind_map]
      let tabVal : Val (.tensor shape ty :: context) (.tensor shape (.index shape)) :=
        .tabulate (.var .head)
      have hEntry : ∀ idx : Shape.Index shape,
          Laws.embed .prob (space (.real .nonneg))
              (Ch.Meaning.Space.Tensor.vmapFactor (grade := .prob)
                (meaning tabVal tabIdxSafe)
                (meaning (vmapDensityEntry values lane.exhibit) entrySafe) idx (point, encode x)) =
            Laws.embed .prob (space (.real .nonneg))
              (meaning lane.exhibit laneCodeSafe
                (point idx, meaning values valuesSafe (encode x) idx, encode x)) := by
        intro idx
        have hIdxVal : meaning tabVal tabIdxSafe (point, encode x) idx = idx := by
          rw [Safe.Values.tabulate_apply _ tabIdxSafe (Safe.var .head) (point, encode x) idx,
            Safe.Values.var_apply (context := .index shape :: .tensor shape ty :: context)
              .head (Safe.var .head) (idx, point, encode x)]
          rfl
        change Laws.embed .prob (space (.real .nonneg))
            (meaning (vmapDensityEntry values lane.exhibit) entrySafe
              (meaning tabVal tabIdxSafe (point, encode x) idx, point, encode x)) = _
        rw [hIdxVal]
        unfold vmapDensityEntry
        let step1Val : Val (.index shape :: .tensor shape ty :: context) argument :=
          .tensorIndex (values.rename beneathTwo) (.var .head)
        let step1Safe : Safe (.ret step1Val) Measure.Set.univ :=
          Safe.ret (Safe.tensorIndex (Safe.rename values beneathTwo valuesSafe) (Safe.var .head))
        let step2Val : Val (argument :: .index shape :: .tensor shape ty :: context) ty :=
          .tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))
        let step2Safe : Safe (.ret step2Val) Measure.Set.univ :=
          Safe.ret (Safe.tensorIndex (Safe.var (.tail (.tail .head))) (Safe.var (.tail .head)))
        let laneRen := lane.exhibit.rename
          (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift
            (beneathTwo (context := context) (first := .index shape) (second := .tensor shape ty))))
        let laneRenSafe : Safe laneRen Measure.Set.univ :=
          Safe.rename lane.exhibit _ laneCodeSafe
        let inner2Safe : Safe (.bind (.ret step2Val) laneRen) Measure.Set.univ :=
          Safe.bind step2Safe laneRenSafe
        erw [bind_embed_everywhere (.ret step1Val) _ entrySafe step1Safe inner2Safe
            (idx, point, encode x),
          Safe.Rules.ret_everywhere_of step1Val step1Safe
            (Safe.tensorIndex (Safe.rename values beneathTwo valuesSafe) (Safe.var .head))
            (idx, point, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        have hStep1 : meaning step1Val
            (Safe.tensorIndex (Safe.rename values beneathTwo valuesSafe) (Safe.var .head))
            (idx, point, encode x) = meaning values valuesSafe (encode x) idx := by
          rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.rename values beneathTwo valuesSafe)
              (Safe.var .head) (idx, point, encode x),
            Safe.Values.var_apply (context := .index shape :: .tensor shape ty :: context)
              .head (Safe.var .head) (idx, point, encode x),
            rename_at values valuesSafe
              (beneathTwo (context := context) (first := .index shape) (second := .tensor shape ty))
              _ (idx, point, encode x) (encode x) (fun _ => rfl)]
          rfl
        change Laws.embed .prob (space (.real .nonneg))
            (meaning (.bind (.ret step2Val) laneRen) inner2Safe
              (meaning step1Val _ (idx, point, encode x), idx, point, encode x)) = _
        rw [hStep1]
        erw [bind_embed_everywhere (.ret step2Val) laneRen inner2Safe step2Safe laneRenSafe
            (meaning values valuesSafe (encode x) idx, idx, point, encode x),
          Safe.Rules.ret_everywhere_of step2Val step2Safe
            (Safe.tensorIndex (Safe.var (.tail (.tail .head))) (Safe.var (.tail .head)))
            (meaning values valuesSafe (encode x) idx, idx, point, encode x),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        have hStep2 : meaning step2Val
            (Safe.tensorIndex (Safe.var (.tail (.tail .head))) (Safe.var (.tail .head)))
            (meaning values valuesSafe (encode x) idx, idx, point, encode x) = point idx := by
          rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var (.tail (.tail .head)))
              (Safe.var (.tail .head))
              (meaning values valuesSafe (encode x) idx, idx, point, encode x),
            Safe.Values.var_apply
              (context := argument :: .index shape :: .tensor shape ty :: context)
              (.tail (.tail .head)) (Safe.var (.tail (.tail .head)))
              (meaning values valuesSafe (encode x) idx, idx, point, encode x),
            Safe.Values.var_apply
              (context := argument :: .index shape :: .tensor shape ty :: context)
              (.tail .head) (Safe.var (.tail .head))
              (meaning values valuesSafe (encode x) idx, idx, point, encode x)]
          rfl
        change Laws.embed .prob (space (.real .nonneg))
            (meaning laneRen laneRenSafe
              (meaning step2Val _ (meaning values valuesSafe (encode x) idx, idx, point, encode x),
                meaning values valuesSafe (encode x) idx, idx, point, encode x)) = _
        rw [hStep2]
        refine congrArg (Laws.embed .prob (space (.real .nonneg))) ?_
        exact rename_at lane.exhibit laneCodeSafe _ laneRenSafe
          (point idx, meaning values valuesSafe (encode x) idx, idx, point, encode x)
          (point idx, meaning values valuesSafe (encode x) idx, encode x) fun boundVar => by
            cases boundVar with
            | head => rfl
            | tail v =>
              cases v with
              | head => rfl
              | tail _ => rfl
      have hProd :
          Ch.Meaning.Space.Tensor.Laws.product .sfin shape
              (fun idx => Hom.comp (Laws.embed .prob (space (.real .nonneg)))
                (Ch.Meaning.Space.Tensor.vmapFactor (grade := .prob)
                  (meaning tabVal tabIdxSafe)
                  (meaning (vmapDensityEntry values lane.exhibit) entrySafe) idx))
              (point, encode x) =
            Ch.Meaning.Space.Tensor.Laws.product .sfin shape
              (fun idx => Hom.constant (QuasiBorel.Space.terminal SFinite.realSource)
                (SFinite.object (space (.real .nonneg)))
                (Laws.embed .prob (space (.real .nonneg))
                  (meaning lane.exhibit laneCodeSafe
                    (point idx, meaning values valuesSafe (encode x) idx, encode x)))) () :=
        Ch.Meaning.Space.Tensor.Laws.product_congr_at .sfin shape _ _ hEntry
      rw [hProd, SFinite.bind_val, Measure.lintegral_bind _ _ hFinMeas]
      have hRetProd : ∀ table : (QuasiBorel.Space.pi fun _ : Shape.Index shape => space (.real .nonneg)).Carrier,
          Measure.lintegral
              (Laws.embed .prob (space (.real .nonneg))
                (meaning (.ret (.reduce .prod (.real .nonneg rfl) (.var .head))) prodRetSafe
                  (Ch.Meaning.Space.Tensor.ofEntries shape (.real .nonneg) table, point, encode x))).val
              ENNReal.finite =
            Shape.fold ENNReal.mul ENNReal.one fun idx => ENNReal.finite (table idx) := by
        intro table
        rw [Safe.Rules.ret_everywhere_of
            (context := .tensor shape (.real .nonneg) :: .tensor shape ty :: context)
            _ prodRetSafe
            (Safe.reduce .prod (.real .nonneg rfl) (Safe.var .head))
            (Ch.Meaning.Space.Tensor.ofEntries shape (.real .nonneg) table, point, encode x),
          Safe.Values.reduce_apply
            (context := .tensor shape (.real .nonneg) :: .tensor shape ty :: context)
            .prod (.real .nonneg rfl) (.var .head) _ (Safe.var .head)
            (Ch.Meaning.Space.Tensor.ofEntries shape (.real .nonneg) table, point, encode x),
          Safe.Values.var_apply
            (context := .tensor shape (.real .nonneg) :: .tensor shape ty :: context)
            .head (Safe.var .head)
            (Ch.Meaning.Space.Tensor.ofEntries shape (.real .nonneg) table, point, encode x),
          Ch.Meaning.Space.Laws.embed_unit]
        refine (Measure.lintegral_dirac _ _ hFinMeas).trans ?_
        exact Density.Lanewise.Product.finite_fold table _
      refine (Measure.lintegral_congr _ hRetProd).trans ?_
      let coordWeight :
          Hom (QuasiBorel.Space.pi fun _ : Shape.Index shape => space (.real .nonneg))
            SFinite.weightSpace :=
        Hom.comp (finFoldWeight (Shape.size shape) (fun _ => finiteWeight))
          (QuasiBorel.Space.tuple fun place =>
            QuasiBorel.Space.project (fun _ : Shape.Index shape => space (.real .nonneg))
              (Shape.unposition shape place))
      have hCoordEq : ∀ table : Shape.Index shape → NNReal,
          Shape.fold ENNReal.mul ENNReal.one (fun idx => ENNReal.finite (table idx)) =
            coordWeight table := by
        intro table
        change (Shape.enumerate shape).foldr (fun idx acc => ENNReal.mul (ENNReal.finite (table idx)) acc)
            ENNReal.one =
          finFoldWeight (Shape.size shape) (fun _ => finiteWeight)
            (fun place => table (Shape.unposition shape place))
        rw [finFoldWeight_apply, Shape.enumerate_positions,
          ← show (List.finRange (Shape.size shape)).map (Shape.unposition shape) =
            List.ofFn (Shape.unposition shape) from List.map_ofFn,
          List.foldr_map]
        rfl
      refine (Measure.lintegral_congr _ hCoordEq).trans ?_
      change Measure.lintegral _ coordWeight = _
      rw [← SFinite.mass_weight]
      dsimp only [coordWeight]
      rw [← tensor_product_weight shape (fun _ => finiteWeight), Ch.Meaning.Space.Tensor.Laws.mass_product]
      refine congrArg (Shape.fold ENNReal.mul ENNReal.one) (funext fun idx => ?_)
      change SFinite.mass (space (.real .nonneg))
          (SFinite.weight finiteWeight
            (Laws.embed .prob (space (.real .nonneg))
              (meaning lane.exhibit laneCodeSafe
                (point idx, meaning values valuesSafe (encode x) idx, encode x)))) =
        laneW (point idx, (x, idx))
      rw [SFinite.mass_weight]
      exact (congrArg (fun p : Probability.Law (space (.real .nonneg)) =>
          Measure.lintegral p.val.val ENNReal.finite) (laneCodeReal (x, idx) (point idx))).trans
        (laneUnbiased (x, idx) (point idx))

end LawQBS

end RePPL.Inference.Weighted.Estimators.Lanewise
