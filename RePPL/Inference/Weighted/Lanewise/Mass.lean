module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Density.Lanewise.Product
public import RePPL.Inference.Exact.Integral.Kernel
public import RePPL.Ch.Meaning.Measurable.Unroll
public import RePPL.Inference.Weighted.Lanewise
public import RePPL.Ch.Meaning.Space.Tensor.Mass
meta import Trust.Claim

@[expose] public section

/-! # The mass of a `vmap`

A `vmap` runs its lanes independently, so its mass is the product of the lanes'
masses: `Z = ∏ᵢ Zᵢ`, with lane `i`'s mass read at that lane's entry.
`vmapMassValue values laneMass` is that product as Church code. It tabulates
the lane's mass over the lanes, reading the body's argument at the bound lane
(`laneAt`), and multiplies with `reduce .prod`.

* `vmapMassValue_eval` reads the delivered product in the extended reals.
* `vmapMassValue_mass` is the semantic rule: when the lane's mass is the body's
  mass at every lane of an input, the delivered product is the `vmap`'s mass
  there. Its premise is read only at the lanes the input has, so a lane mass
  that holds only where the values put the body is enough.
* `vmapMass` is the rule as an answer. A mass answer for the body, asked at
  `vmapEncode`, the body's environment at each parameter and lane, gives the
  `vmap`'s mass answer, and the exhibit multiplies the lane's delivered mass
  over the lanes.

The pixel block in `RePPL/Inference/Weighted/Estimators/Collapsed.lean` is one instance: its
lane is a pixel, and its mass is this product of the pixel's two-term sums.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Lanewise.Mass

open Density.Lanewise

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable.Unroll RePPL.Ch.Carrier.Kernel RePPL.Ch.Surface.Derived.Unroll RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Exact.Plan

section Mass

variable {context : Ctx} {shape : Shape} {argument : Ty}

/-- The mass of `vmap values body` as Church code: the product, over the lanes,
of the lane's mass read at the lane's entry of `values`. -/
def vmapMassValue (values : context ⊢ argument^shape)
    (laneMass : Val (argument :: context) (.real .nonneg)) : context ⊢ ℝ≥0 :=
  let index : Val (.index shape :: context) (.index shape) := ch% lane ⊢ lane
  ch% product (tabulate fun (lane : Fin shape) => laneMass.subst (laneAt values index))

/-- The product is pure when the values and the lane's mass are. -/
theorem vmapMassValue_pure (environment : FirstOrderContext context)
    {values : context ⊢ argument^shape} {laneMass : Val (argument :: context) (.real .nonneg)}
    (valuesPure : Pure values) (lanePure : Pure laneMass) : Pure (vmapMassValue values laneMass) :=
  subst_pure lanePure _ (laneAt_pure environment valuesPure (lane := .var .head) rfl)

/-- The product is measurable when the values and the lane's mass are. -/
theorem vmapMassValue_measurable {environment : FirstOrderContext context}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {laneMass : Val (argument :: context) (.real .nonneg)} {lanePure : Pure laneMass}
    (laneMeasurable : ValueMeasurable (FirstOrderContext.cons argumentType environment)
      (.real .nonneg) laneMass lanePure) :
    ValueMeasurable environment (.real .nonneg) (vmapMassValue values laneMass)
      (vmapMassValue_pure environment valuesPure lanePure) :=
  let reading := laneAt_measurable argumentType (.index shape) valuesMeasurable
    (ValueMeasurable.var (FirstOrderContext.cons (.index shape) environment) .head)
  ValueMeasurable.reduce .prod (.real .nonneg rfl)
    (ValueMeasurable.tabulate (elementType := (.real .nonneg))
      (ValueMeasurable.subst laneMeasurable _ reading.pure reading.measurable))

/-- The delivered product, read in the extended reals, is the product of the
lane's masses at the lanes' entries. -/
theorem vmapMassValue_eval (environment : FirstOrderContext context)
    (values : context ⊢ argument^shape) (laneMass : Val (argument :: context) (.real .nonneg))
    (valuesPure : Pure values) (lanePure : Pure laneMass)
    (pure : Pure (vmapMassValue values laneMass)) (input : Env base context) :
    ENNReal.finite ((vmapMassValue values laneMass).eval base pure input) =
      Shape.fold ENNReal.mul ENNReal.one (fun index =>
        ENNReal.finite
          (laneMass.eval base lanePure (values.eval base valuesPure input index, input))) := by
  have images : ∀ {ty : Ty} (boundVar : Var (argument :: context) ty),
      Pure (laneAt values (.var .head) boundVar) := fun boundVar =>
        laneAt_pure environment valuesPure (lane := .var .head) rfl boundVar
  have entry : Pure (laneMass.subst (laneAt values (.var .head))) := pure
  simp only [vmapMassValue, phrase_eval]
  change ENNReal.finite ((Shape.enumerate shape).foldr (fun index total => NNReal.mul
    ((laneMass.subst (laneAt values (.var .head))).eval base entry (index, input)) total)
      (NNReal.ofRat 1 (by decide))) = _
  refine (Product.finite_fold
      (fun index => (laneMass.subst (laneAt values (.var .head))).eval base entry (index, input))
      _).trans
    ?_
  unfold Shape.fold
  apply congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
  funext index total
  rw [eval_subst_pure lanePure _ images,
      laneAt_eval values valuesPure (.var .head) rfl images index input] <;>
    (try simp only [phrase_eval, Var.get]) <;>
    rfl

/-- The mass rule. When the lane's mass is the body's mass at every lane of an
input, the delivered product is the `vmap`'s mass there. -/
@[trust_claim] theorem vmapMassValue_mass {environment : FirstOrderContext context} {ty : Ty}
    {result : FirstOrder ty} {grade : Grade} (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (body : GradedKernel (FirstOrderContext.cons argumentType environment).space result.space grade)
    {laneMass : Val (argument :: context) (.real .nonneg)} (lanePure : Pure laneMass)
    (pure : Pure (vmapMassValue values laneMass)) (input : Env base context)
    (masses : ∀ index,
      body.kernel (values.eval base valuesPure input index, input) Set.univ =
        ENNReal.finite
          (laneMass.eval base lanePure (values.eval base valuesPure input index, input))) :
    ENNReal.finite ((vmapMassValue values laneMass).eval base pure input) =
      (GradedKernel.product shape (Product.lanes argumentType values valuesMeasurable body)).kernel
        input Set.univ := by
  rw [vmapMassValue_eval environment values laneMass valuesPure lanePure pure input]
  refine Eq.trans ?_
    (Product.product_univ shape (Product.lanes argumentType values valuesMeasurable body)
      input).symm
  exact congrArg (fun mass => Shape.fold ENNReal.mul ENNReal.one mass)
    (funext fun index => (masses index).symm)

end Mass

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {grade : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The mass rule as an answer: a mass answer for the body at every parameter
and lane gives the `vmap`'s, whose exhibit multiplies the lane's delivered mass
over the lanes. -/
@[macro_inline, trust_claim] def vmapMass {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: context) grade ty}
    (bodyInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons argumentType environment) result body)
    (lane : Exact.Encoded.MassAnswer _ _ body
      (vmapEncoding argumentType valuesMeasurable measurable)) :
    Exact.Law.Continuous.Law.IntegralAnswer (Exact.Encoded.lawEncoding measurable)
      (.vmap values body) (fun _ => ENNReal.one) where
  exhibit := Exact.Law.Continuous.Law.Scalar.ofChurchValue (environment := environment)
    (⟨vmapMassValue values lane.exhibit.value,
      ⟨_,
        vmapMassValue_measurable argumentType valuesMeasurable
          (lane.exhibit.toChurchValue
            (FirstOrderContext.cons argumentType environment)).evidence.measurable⟩⟩ :
      ChurchValue environment (.real .nonneg))
  holds := by
    refine (Exact.Integral.Kernel.massToLaw (e := environment) (o := .tensor shape result)
      (encode := encode) (measurable := measurable) ⟨_, ?_⟩).holds
    let lane := Exact.Integral.Kernel.massToKernel
      (e := FirstOrderContext.cons argumentType environment) result lane
    let interpretation := Meaning.Safe.FirstOrder.FirstOrderInterpretation.vmap (e := environment)
      argumentType valuesPure bodyInterpretation
    apply law_view_of interpretation
    refine ⟨fun parameter =>
        lintegral (interpretation.kernel (encode parameter)) (fun _ => ENNReal.one),
      fun parameter => rfl, fun parameter => ?_⟩
    refine ((vmapMassValue_mass argumentType valuesMeasurable bodyInterpretation.graded
          lane.exhibit.evidence.pure _ (encode parameter) fun index => ?_).trans
        ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm).trans
      ?_
    · have satisfied := lane.satisfaction (parameter, index)
      rw [law_target_reading_apply lane bodyInterpretation (parameter, index)] at satisfied
      exact (ENNReal.one_mul _).symm.trans ((lintegral_const _ ENNReal.one).symm.trans
        (satisfied.trans (lane.realization (parameter, index)).symm))
    · dsimp only
      rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_vmap_apply argumentType
          interpretation bodyInterpretation valuesPure (encode parameter)]
      rfl

end Answer

section Law

open Probability Probability.QuasiBorel
open Ch.Syntax.Binding

variable {context : Ctx} {shape : Shape} {argument ty : Ty} {grade : Grade}

/-- `vmapMassValue` is pure at any QBS context and argument type when `values`
and `laneMass` are pure. -/
@[trust_claim] theorem vmapMassValue_pure_at {values : context ⊢ argument^shape}
    {laneMass : Val (argument :: context) (.real .nonneg)}
    (valuesPure : Pure values) (lanePure : Pure laneMass) :
    Pure (vmapMassValue values laneMass) := by
  change Phrase.admitted (laneMass.subst (laneAt values (.var .head))) = true
  refine Phrase.admitted_subst laneMass ?_ lanePure
  intro _ boundVar hTotal
  cases boundVar with
  | head =>
      change (Phrase.admitted (values.rename (Renaming.weaken (.index shape))) &&
        (Ty.index shape).total) = true
      rw [Phrase.admitted_rename values (Renaming.weaken (.index shape)), valuesPure]
      rfl
  | tail inner => exact hTotal

/-- In QBS semantics, `vmapMassValue` evaluates to the product over lanes of
`laneMass` evaluated at each lane's entry of `values`. -/
@[trust_claim] theorem vmapMassValue_meaning {values : context ⊢ argument^shape}
    {laneMass : Val (argument :: context) (.real .nonneg)}
    (valuesSafe : Meaning.Safe values Set.univ) (laneSafe : Meaning.Safe laneMass Set.univ)
    (safe : Meaning.Safe (vmapMassValue values laneMass) Set.univ)
    (input : (Types.environment context).Carrier) :
    ENNReal.finite (Meaning.Safe.Meaning.meaning (vmapMassValue values laneMass) safe input) =
      Shape.fold ENNReal.mul ENNReal.one (fun index =>
        ENNReal.finite (Meaning.Safe.Meaning.meaning laneMass laneSafe
          (Meaning.Safe.Meaning.meaning values valuesSafe input index, input))) := by
  have subSafe : ∀ {ty' : Ty} (boundVar : Var (argument :: context) ty'),
      Meaning.Safe (laneAt values (.var .head) boundVar) Set.univ
    | _, .head => Meaning.Safe.tensorIndex
        (Meaning.Safe.rename values (Renaming.weaken (.index shape)) valuesSafe)
        (Meaning.Safe.var .head)
    | _, .tail inner => Meaning.Safe.var (.tail inner)
  have entrySafe : Meaning.Safe (laneMass.subst (laneAt values (.var .head))) Set.univ :=
    Meaning.Safe.subst laneMass (laneAt values (.var .head)) subSafe laneSafe
  have tabSafe : Meaning.Safe (.tabulate (laneMass.subst (laneAt values (.var .head)))) Set.univ :=
    Meaning.Safe.tabulate entrySafe
  unfold vmapMassValue
  rw [Meaning.Safe.Values.reduce_apply .prod (.real .nonneg rfl) _ safe tabSafe input]
  refine (Product.finite_fold _ (Shape.enumerate shape)).trans ?_
  unfold Shape.fold
  apply congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
  funext index total
  rw [Meaning.Safe.Values.tabulate_apply _ tabSafe entrySafe input index]
  have entryEq : Meaning.Safe.Meaning.meaning (laneMass.subst (laneAt values (.var .head)))
        entrySafe (index, input) =
      Meaning.Safe.Meaning.meaning laneMass laneSafe
        (Meaning.Safe.Meaning.meaning values valuesSafe input index, input) := by
    refine Meaning.Safe.Meaning.subst_at laneMass laneSafe (laneAt values (.var .head)) subSafe
      entrySafe (index, input)
      (Meaning.Safe.Meaning.meaning values valuesSafe input index, input) ?_
    intro _ boundVar
    cases boundVar with
    | head =>
        change Meaning.Safe.Meaning.meaning
            (.tensorIndex (values.rename (Renaming.weaken (.index shape))) (.var .head))
            (subSafe .head) (index, input) = _
        rw [Meaning.Safe.Rules.tensorIndex_apply _ _ (subSafe .head)
            (Meaning.Safe.rename values (Renaming.weaken (.index shape)) valuesSafe)
            (Meaning.Safe.var .head) (index, input),
          Meaning.Safe.Values.var_apply (context := .index shape :: context) .head
            (Meaning.Safe.var .head) (index, input),
          Meaning.Safe.Meaning.rename_at values valuesSafe (Renaming.weaken (.index shape)) _
            (index, input) input (fun _ => rfl)]
        rfl
    | tail inner =>
        exact Meaning.Safe.Values.var_apply (context := .index shape :: context) (.tail inner)
          (Meaning.Safe.var (.tail inner)) (index, input)
  rw [entryEq]

/-- Mass rule at `vmap` over any QBS encoding, argument type, and result type
(zero `FirstOrder` premises). -/
@[macro_inline, trust_claim] def vmapMassAt {X : Core.Law.QSpace}
    {encode : Hom X (Types.environment context)} {values : context ⊢ argument^shape}
    (valuesPure : Pure values := by rfl)
    {body : Code (argument :: context) grade ty}
    (lane : Exact.Law.Continuous.Law.IntegralAnswer
      (Weighted.Lanewise.laneEncoding (Meaning.Safe.of_pure valuesPure Set.univ) encode)
      body (fun _ => ENNReal.one)) :
    Exact.Law.Continuous.Law.IntegralAnswer encode (.vmap values body) (fun _ => ENNReal.one) where
  exhibit := ⟨vmapMassValue values lane.exhibit.value,
    vmapMassValue_pure_at valuesPure lane.exhibit.executable⟩
  holds := by
    obtain ⟨_, _, ⟨bodySafe, rfl⟩, satisfied, realizes⟩ := lane.holds
    have valuesSafe : Meaning.Safe values Set.univ := Meaning.Safe.of_pure valuesPure Set.univ
    have targetSafe : Meaning.Safe (.vmap values body) Set.univ :=
      Meaning.Safe.vmap valuesSafe (Meaning.Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    let exhibit : Exact.Law.Continuous.Law.Scalar context :=
      ⟨vmapMassValue values lane.exhibit.value,
        vmapMassValue_pure_at valuesPure lane.exhibit.executable⟩
    refine ⟨_, fun x => ENNReal.finite (exhibit.eval (encode x)),
      Core.Law.lawDenotation _ targetSafe, fun x => ?_, fun _ => rfl⟩
    let input := encode x
    change lintegral
        (Monad.Laws.embed grade (Types.space (.tensor shape ty))
          (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input)).val
        (fun _ => ENNReal.one) =
      ENNReal.finite (exhibit.eval input)
    rw [lintegral_const, ENNReal.one_mul]
    change SFinite.mass (Types.space (.tensor shape ty))
        (Monad.Laws.embed grade (Types.space (.tensor shape ty))
          (Meaning.Safe.Meaning.meaning (.vmap values body) targetSafe input)) = _
    erw [Meaning.Safe.Values.vmap_apply values body targetSafe valuesSafe bodySafe input,
      Laws.embed_map grade (Tensor.ofEntries shape ty), Laws.embed_product grade shape,
      SFinite.mass_map, Tensor.Laws.mass_product,
      vmapMassValue_meaning valuesSafe lane.exhibit.safe exhibit.safe input]
    refine congrArg (Shape.fold ENNReal.mul ENNReal.one) (funext fun index => ?_)
    have laneEq := (satisfied (x, index)).trans (realizes (x, index)).symm
    rw [lintegral_const, ENNReal.one_mul] at laneEq
    exact laneEq

end Law

end RePPL.Inference.Weighted.Lanewise.Mass
