import RePPL.Ag.Lanewise.Product
import RePPL.Ch.Semantics.Unrolling
import Trust.Claim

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

The pixel block in `RePPL/Ag/Templates/Collapsed.lean` is one instance: its
lane is a pixel, and its mass is this product of the pixel's two-term sums.
-/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous

section Mass

variable {context : Ctx} {shape : Shape} {argument : Ty}

/-- The mass of `vmap values body` as Church code: the product, over the lanes,
of the lane's mass read at the lane's entry of `values`. -/
def vmapMassValue (values : context ⊢ argument^shape) (laneMass : Val (argument :: context) .nnreal) :
    context ⊢ ℝ≥0 :=
  .reduce .prod .nnreal (.tabulate (laneMass.subst (laneAt values (.var .head))))

/-- The product is pure when the values and the lane's mass are. -/
theorem vmapMassValue_pure (environment : FirstOrderContext context)
    {values : context ⊢ argument^shape} {laneMass : Val (argument :: context) .nnreal}
    (valuesPure : Pure values) (lanePure : Pure laneMass) :
    Pure (vmapMassValue values laneMass) :=
  subst_pure lanePure _ (laneAt_pure environment valuesPure (lane := .var .head) rfl)

/-- The product is measurable when the values and the lane's mass are. -/
theorem vmapMassValue_measurable {environment : FirstOrderContext context}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {laneMass : Val (argument :: context) .nnreal} {lanePure : Pure laneMass}
    (laneMeasurable : ValueMeasurable (FirstOrderContext.cons argumentType environment) .nnreal
      laneMass lanePure) :
    ValueMeasurable environment .nnreal (vmapMassValue values laneMass)
      (vmapMassValue_pure environment valuesPure lanePure) :=
  let reading := laneAt_measurable argumentType (.index shape) valuesMeasurable
    (ValueMeasurable.var (FirstOrderContext.cons (.index shape) environment) .head)
  ValueMeasurable.reduce .prod .nnreal (ValueMeasurable.tabulate (elementType := .nnreal)
    (ValueMeasurable.subst laneMeasurable _ reading.pure reading.measurable))

/-- The delivered product, read in the extended reals, is the product of the
lane's masses at the lanes' entries. -/
theorem vmapMassValue_eval (environment : FirstOrderContext context)
    (values : context ⊢ argument^shape) (laneMass : Val (argument :: context) .nnreal)
    (valuesPure : Pure values) (lanePure : Pure laneMass)
    (pure : Pure (vmapMassValue values laneMass)) (input : Env base context) :
    ENNReal.finite ((vmapMassValue values laneMass).eval base pure input) =
      Shape.fold ENNReal.mul ENNReal.one (fun index => ENNReal.finite
        (laneMass.eval base lanePure (values.eval base valuesPure input index, input))) := by
  have images : ∀ {ty : Ty} (boundVar : Var (argument :: context) ty),
      Pure (laneAt values (.var .head) boundVar) :=
    fun boundVar => laneAt_pure environment valuesPure (lane := .var .head) rfl boundVar
  have entry : Pure (laneMass.subst (laneAt values (.var .head))) := pure
  change ENNReal.finite ((Shape.enumerate shape).foldr (fun index total => base.nnrealMul
    ((laneMass.subst (laneAt values (.var .head))).eval base entry (index, input)) total)
      (base.nnrealLiteral 1)) = _
  rw [finite_fold]
  unfold Shape.fold
  apply congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
  funext index total
  rw [eval_subst_pure lanePure _ images,
    laneAt_eval values valuesPure (.var .head) rfl images index input] <;> rfl

/-- The mass rule. When the lane's mass is the body's mass at every lane of an
input, the delivered product is the `vmap`'s mass there. -/
@[trust_claim] theorem vmapMassValue_mass {environment : FirstOrderContext context} {ty : Ty}
    {result : FirstOrder ty} {grade : Grade} (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade)
    {laneMass : Val (argument :: context) .nnreal} (lanePure : Pure laneMass)
    (pure : Pure (vmapMassValue values laneMass)) (input : Env base context)
    (masses : ∀ index, body.kernel (values.eval base valuesPure input index, input) Set.univ =
      ENNReal.finite (laneMass.eval base lanePure (values.eval base valuesPure input index, input))) :
    ENNReal.finite ((vmapMassValue values laneMass).eval base pure input) =
      (Meaning.vmap argumentType values valuesMeasurable body).kernel input Set.univ := by
  rw [vmapMassValue_eval environment values laneMass valuesPure lanePure pure input]
  refine Eq.trans ?_
    (product_univ shape (lanes argumentType values valuesMeasurable body) input).symm
  exact congrArg (fun mass => Shape.fold ENNReal.mul ENNReal.one mass)
    (funext fun index => (masses index).symm)

end Mass

/-! ### The rule as an answer -/

section Answer

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument ty : Ty}
  {grade : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The mass rule as an answer: a mass answer for the body at every parameter
and lane gives the `vmap`'s, whose exhibit multiplies the lane's delivered mass
over the lanes. The lane answer's ledger is the rule's. -/
@[macro_inline, trust_claim] def vmapMass {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: context) grade ty}
    (bodyInterpretation : Nonempty (Interpretation (FirstOrderContext.cons argumentType environment)
      result body))
    (lane : ChurchIntegralAnswer (Space.product source (Space.discrete (Shape.Index shape)))
      (FirstOrderContext.cons argumentType environment) result
      (vmapEncode values encode (pure := valuesPure))
      (vmapEncode_measurable argumentType valuesMeasurable measurable) grade body
      (fun _ => ENNReal.one)) :
    ChurchIntegralAnswer source environment (.tensor shape result) encode measurable grade
      (.vmap values body) (fun _ => ENNReal.one) where
  exhibit := (⟨vmapMassValue values lane.exhibit.value,
    ⟨_, vmapMassValue_measurable argumentType valuesMeasurable lane.exhibit.evidence.measurable⟩⟩ :
      ChurchValue environment .nnreal)
  ledger := lane.ledger
  holds := by
    let interpretation := Interpretation.vmap argumentType valuesMeasurable
      (chosen bodyInterpretation)
    obtain ⟨law, denotes, viewed⟩ :=
      lawFamilyDenotation source environment (.tensor shape result) encode measurable interpretation
    refine ⟨law,
      fun parameter => lintegral (⟦interpretation⟧ (encode parameter)) (fun _ => ENNReal.one),
      denotes, fun parameter => by rw [viewed]; rfl, fun parameter => ?_⟩
    refine (vmapMassValue_mass argumentType valuesMeasurable (chosen bodyInterpretation).meaning
      lane.exhibit.evidence.pure _ (encode parameter) fun index => ?_).trans
      ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm
    have satisfied := lane.satisfaction (parameter, index)
    rw [law_target_apply lane (chosen bodyInterpretation) (parameter, index)] at satisfied
    exact (ENNReal.one_mul _).symm.trans ((lintegral_const _ ENNReal.one).symm.trans
      (satisfied.trans (lane.realization (parameter, index)).symm))

end Answer

end RePPL.Ag.Lanewise
