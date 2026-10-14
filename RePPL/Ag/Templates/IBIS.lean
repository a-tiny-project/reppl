import RePPL.Ag.Templates.Prefixes
import RePPL.Ag.Templates.Collapsed
import Trust.Claim

/-! # IBIS over a plate of static shape

A plate with a shared parameter draws `θ`, runs a `vmap` whose lanes read `θ`,
and keeps `θ`:

    Code.collapse prior (vmap values body)

Its law is the prior reweighted by the plate's mass, `∏ₖ Zₖ(θ)`, where `Zₖ(θ)`
is lane `k`'s mass at its entry of `values`. Importance on `θ` alone weights
each draw by the whole product, which degrades as the posterior concentrates.
Chopin's IBIS adds the lanes one at a time and moves `θ` between them.

No lane reads another, so the plate is a chain over its lanes. Lane `k`'s step,
`plateStep values body k`, runs the body at lane `k`, discards the draw, and
keeps `θ`. The chain over `Shape.enumerate shape` starts at the prior.
`plate_chain` proves that the plate and the chain have one kernel. The chain's
kernel is the prior reweighted by the lane masses, one bind at a time
(`collapse_apply`). The plate's kernel is the prior reweighted by the `vmap`'s
mass, which is the same product, folded in the same order (`product_univ`).

`ibis` is sequential Monte Carlo over the chain's prefixes. At prefix `t` it
resamples, extends by lane `t`, and, when a refresh is given, moves `θ` by a
kernel that leaves prefix `t + 1` invariant. Extending by lane `k` keeps `θ` and
multiplies the weight by `Zₖ(θ)` (`laneExtend`). The premise is one mass answer
for the body, asked at every parameter, `θ` and lane. The refresh is indexed by
prefix (`PlateRefresh`), since it moves `θ`, which every prefix shares.
`Prefixes.lean`'s refresh moves the step's new block. `ibis` is not registered,
because the refresh is the caller's choice.

When a lane's mass is only estimated, the extension draws the estimate and the
refresh becomes PMMH on `(θ, ŵ)`. That is SMC², and it is not here.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open RePPL.Ag.Continuous RePPL.Ag.Lanewise
open Ch Ch.Semantics

/-! ### Reading one lane -/

section Lane

variable {context : Ctx} {shape : Shape} {argument : Ty}

/-- Read the body's argument at lane `lane` of `values`, and every other
variable in place. -/
@[trust_claim] def laneRead (values : context ⊢ argument^shape) (lane : Shape.Index shape) :
    RePPL.Ch.Substitution (argument :: context) context := fun boundVar =>
  match boundVar with
  | .head => .tensorIndex values (.literal (.index shape) lane)
  | .tail inner => .var inner

/-- Reading a lane is pure when the values are. -/
@[trust_claim] theorem laneRead_pure (environment : FirstOrderContext context)
    {values : context ⊢ argument^shape} (valuesPure : Pure values) (lane : Shape.Index shape) :
    ∀ {ty : Ty} (boundVar : Var (argument :: context) ty), Pure (laneRead values lane boundVar)
  | _, .head => Bool.and_eq_true_iff.mpr ⟨valuesPure, rfl⟩
  | _, .tail boundVar => (environment.lookup boundVar).total

/-- Reading a lane is a measurable substitution when the values are
measurable. -/
@[trust_claim] theorem laneRead_measurable {environment : FirstOrderContext context}
    (argumentType : FirstOrder argument) {values : context ⊢ argument^shape}
    {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (lane : Shape.Index shape) :
    MeasurableSubstitution (FirstOrderContext.cons argumentType environment) environment
      (laneRead values lane) where
  pure := laneRead_pure environment valuesPure lane
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact ValueMeasurable.tensorIndex (elementType := argumentType) valuesMeasurable
          (ValueMeasurable.literal environment (.index shape) lane)
    | tail boundVar => exact ValueMeasurable.var environment boundVar

/-- Reading a lane evaluates the values at the lane. -/
@[trust_claim] theorem laneRead_eval (values : context ⊢ argument^shape) (valuesPure : Pure values)
    (lane : Shape.Index shape)
    (images : ∀ {ty : Ty} (boundVar : Var (argument :: context) ty),
      Pure (laneRead values lane boundVar))
    (input : Env base context) :
    RePPL.Ch.Substitution.eval base (laneRead values lane) images input =
      (values.eval base valuesPure input lane, input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail inner => rfl

end Lane

/-! ### A lane's step under the shared parameter -/

section Step

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument shared ty : Ty}
  {environment : FirstOrderContext context} {sharedType : FirstOrder shared}
  {result : FirstOrder ty} {values : (context, shared) ⊢ argument^shape}
  {valuesPure : Pure values}

/-- Lane `lane` under the shared parameter: run the body at the lane's entry of
`values`, discard the draw, and keep the parameter. -/
@[trust_claim] def plateStep (values : (context, shared) ⊢ argument^shape)
    (body : Code (argument :: shared :: context) .sfin ty) (lane : Shape.Index shape) :
    (context, shared) ⊢ Measure shared :=
  .bind (body.subst (laneRead values lane)) (.ret (.var (.tail .head)))

/-- A lane step's interpretation, from the body's. -/
@[trust_claim] noncomputable def plateStepInterpretation (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body)
    (lane : Shape.Index shape) :
    Interpretation (FirstOrderContext.cons sharedType environment) sharedType
      (plateStep values body lane) :=
  (bodyInterpretation.subst _ _ (laneRead_measurable argumentType valuesMeasurable lane)).bind
    (Interpretation.ret (.var (.tail .head)) (ValueMeasurable.var _ (.tail .head)))

/-- Lane `lane`'s mass at a value of the shared parameter. -/
@[trust_claim] noncomputable def laneMass {body : Code (argument :: shared :: context) .sfin ty}
    {laneEnvironment : FirstOrderContext (argument :: shared :: context)}
    (bodyInterpretation : Interpretation laneEnvironment result body)
    (valuesPure : Pure values) (lane : Shape.Index shape) (point : shared.denote base)
    (input : Env base context) : ENNReal :=
  ⟦bodyInterpretation⟧ (values.eval base valuesPure (point, input) lane, point, input) Set.univ

@[trust_claim] theorem laneMass_measurable (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body)
    (lane : Shape.Index shape) (input : Env base context) :
    ENNRealMeasurable sharedType.space
      (fun point => laneMass bodyInterpretation valuesPure lane point input) :=
  ENNRealMeasurable.comp (⟦bodyInterpretation⟧.measurable (Space.univ _))
    (MeasurableMap.comp
      (Space.pair_measurable (MeasurableMap.comp (Space.coordinate_measurable _ lane)
        valuesMeasurable) (MeasurableMap.identity _))
      (Space.pair_measurable (MeasurableMap.identity sharedType.space)
        (MeasurableMap.constant sharedType.space environment.space input)))

/-- A lane step keeps the parameter, weighted by the lane's mass there. -/
@[trust_claim] theorem plateStep_lintegral (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body)
    (lane : Shape.Index shape) (point : shared.denote base) (input : Env base context)
    {function : shared.denote base → ENNReal}
    (measurable : ENNRealMeasurable sharedType.space function) :
    lintegral (⟦plateStepInterpretation (environment := environment) (sharedType := sharedType)
        argumentType valuesMeasurable bodyInterpretation lane⟧
        (point, input)) function =
      ENNReal.mul (function point) (laneMass bodyInterpretation valuesPure lane point input) := by
  unfold plateStepInterpretation
  rw [Interpretation.bind_ret_apply _ (.var (.tail .head)) (ValueMeasurable.var _ (.tail .head)),
    lintegral_map _ _ _ measurable]
  change lintegral (⟦bodyInterpretation⟧ (RePPL.Ch.Substitution.eval base (laneRead values lane)
    _ (point, input))) (fun _ => function point) = _
  rw [laneRead_eval values valuesPure lane
      (laneRead_measurable argumentType valuesMeasurable lane).pure,
    lintegral_const]
  rfl

end Step

/-! ### The plate is a chain -/

section Chain

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument shared ty : Ty}
  {environment : FirstOrderContext context} {sharedType : FirstOrder shared}
  {result : FirstOrder ty} {values : (context, shared) ⊢ argument^shape}
  {valuesPure : Pure values}

/-- The product of the masses of `lanes`, folded as a product reduction folds. -/
@[trust_claim] noncomputable def plateMass {body : Code (argument :: shared :: context) .sfin ty}
    {laneEnvironment : FirstOrderContext (argument :: shared :: context)}
    (bodyInterpretation : Interpretation laneEnvironment result body)
    (valuesPure : Pure values) (lanes : List (Shape.Index shape)) (point : shared.denote base)
    (input : Env base context) : ENNReal :=
  lanes.foldr (fun lane total =>
    ENNReal.mul (laneMass bodyInterpretation valuesPure lane point input) total) ENNReal.one

@[trust_claim] theorem plateMass_measurable (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body)
    (input : Env base context) :
    (lanes : List (Shape.Index shape)) → ENNRealMeasurable sharedType.space
      (fun point => plateMass bodyInterpretation valuesPure lanes point input)
  | [] => ENNRealMeasurable.constant _ ENNReal.one
  | lane :: lanes =>
      (laneMass_measurable (environment := environment) (sharedType := sharedType)
          argumentType valuesMeasurable bodyInterpretation lane input).mul
        (plateMass_measurable argumentType valuesMeasurable bodyInterpretation input lanes)

/-- The chain's interpretation over `lanes`, from the initial program's. -/
@[trust_claim] noncomputable def plateChainInterpretation (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body) :
    (lanes : List (Shape.Index shape)) → {initial : context ⊢ Measure shared} →
      Interpretation environment sharedType initial →
      Interpretation environment sharedType (chain initial (plateStep values body) lanes)
  | [], _, initialInterpretation => initialInterpretation
  | lane :: lanes, _, initialInterpretation =>
      plateChainInterpretation argumentType valuesMeasurable bodyInterpretation lanes
        (initialInterpretation.bind
          (plateStepInterpretation (environment := environment) (sharedType := sharedType)
              argumentType valuesMeasurable bodyInterpretation lane))

/-- The chain over `lanes` is the initial program reweighted by the product of
their masses. -/
@[trust_claim] theorem plateChain_apply (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body) (input : Env base context) :
    (lanes : List (Shape.Index shape)) → {initial : context ⊢ Measure shared} →
      (initialInterpretation : Interpretation environment sharedType initial) →
      ⟦plateChainInterpretation argumentType valuesMeasurable bodyInterpretation lanes
          initialInterpretation⟧ input =
        (⟦initialInterpretation⟧ input).withDensity
          (fun point => plateMass bodyInterpretation valuesPure lanes point input)
  | [], _, initialInterpretation => (Measure.withDensity_one _).symm
  | lane :: lanes, _, initialInterpretation => by
      have stepped : ⟦initialInterpretation.bind
          (plateStepInterpretation (environment := environment) (sharedType := sharedType)
              argumentType valuesMeasurable bodyInterpretation lane)⟧ input =
          (⟦initialInterpretation⟧ input).withDensity
            (fun point => laneMass bodyInterpretation valuesPure lane point input) := by
        refine (collapse_apply initialInterpretation
          (bodyInterpretation.subst _ _ (laneRead_measurable argumentType valuesMeasurable lane))
          input).trans ?_
        refine congrArg
          (fun density => Measure.withDensity (⟦initialInterpretation⟧ input) density)
          (funext fun point => ?_)
        change ⟦bodyInterpretation⟧ (RePPL.Ch.Substitution.eval base (laneRead values lane) _
          (point, input)) Set.univ = _
        rw [laneRead_eval values valuesPure lane
          (laneRead_measurable argumentType valuesMeasurable lane).pure]
        rfl
      change ⟦plateChainInterpretation argumentType valuesMeasurable bodyInterpretation lanes
        (initialInterpretation.bind
          (plateStepInterpretation (environment := environment) (sharedType := sharedType)
              argumentType valuesMeasurable bodyInterpretation lane))⟧
          input = _
      rw [plateChain_apply argumentType valuesMeasurable bodyInterpretation input lanes, stepped,
        Measure.withDensity_withDensity _
          (laneMass_measurable (environment := environment) (sharedType := sharedType)
              argumentType valuesMeasurable bodyInterpretation lane input)
          (plateMass_measurable (environment := environment) (sharedType := sharedType)
              argumentType valuesMeasurable bodyInterpretation input lanes)]
      rfl

/-- The plate law: a plate with a shared parameter and its chain over the lanes
have one kernel. -/
@[trust_claim] theorem plate_chain (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyInterpretation : Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment))
      result body)
    {prior : context ⊢ Measure shared}
    (priorInterpretation : Interpretation environment sharedType prior)
    (input : Env base context) :
    ⟦collapseInterpretation priorInterpretation
        (Interpretation.vmap argumentType valuesMeasurable bodyInterpretation)⟧ input =
      ⟦plateChainInterpretation argumentType valuesMeasurable bodyInterpretation
        (Shape.enumerate shape) priorInterpretation⟧ input := by
  rw [plateChain_apply, collapse_apply]
  refine congrArg (fun density => Measure.withDensity (⟦priorInterpretation⟧ input) density)
    (funext fun point => ?_)
  refine (product_univ shape (lanes argumentType values valuesMeasurable
    bodyInterpretation.meaning) (point, input)).trans ?_
  unfold Shape.fold
  rfl

end Chain

/-! ### IBIS -/

section IBIS

variable {α : Type} {source : Space α} {context : Ctx} {shape : Shape} {argument shared ty : Ty}
  {environment : FirstOrderContext context} {sharedType : FirstOrder shared}
  {result : FirstOrder ty} {values : (context, shared) ⊢ argument^shape}
  {valuesPure : Pure values} {encoding : Encoding source environment}
  {count : Nat} [NeZero count]

variable (source environment sharedType result encoding) in
/-- The body's mass at every parameter, value of the shared parameter, and
lane, read at the lane's entry of `values`. -/
@[trust_claim] abbrev PlateLaneMass (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    (body : Code (argument :: shared :: context) .sfin ty) :=
  ChurchIntegralAnswer
    (Space.product (Space.product source sharedType.space) (Space.discrete (Shape.Index shape)))
    (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) result
    (vmapEncode values (Encoding.extend sharedType (inner := encoding)).encode (pure := valuesPure))
    (vmapEncode_measurable argumentType valuesMeasurable
      (Encoding.extend sharedType (inner := encoding)).measurable)
    .sfin body (fun _ => ENNReal.one)

/-- Lane `lane`'s delivered mass under the shared parameter: the body's mass
code read at the lane. -/
@[trust_claim] def laneWeight (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    (mass : ChurchValue
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) .nnreal)
    (lane : Shape.Index shape) :
    ChurchValue (FirstOrderContext.cons sharedType environment) .nnreal where
  value := mass.value.subst (laneRead values lane)
  evidence := ⟨_, ValueMeasurable.subst mass.evidence.measurable _
    (laneRead_measurable argumentType valuesMeasurable lane).pure
    (laneRead_measurable argumentType valuesMeasurable lane).measurable⟩

@[trust_claim] theorem laneWeight_eval (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    (mass : ChurchValue
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) .nnreal)
    (lane : Shape.Index shape) (input : Env base (shared :: context)) :
    (laneWeight (environment := environment) (sharedType := sharedType)
        argumentType valuesMeasurable mass lane).eval input =
      mass.eval (values.eval base valuesPure input lane, input) := by
  exact (eval_subst_pure mass.evidence.pure _
    (laneRead_measurable argumentType valuesMeasurable lane).pure _ input).trans
    (congrArg (mass.value.eval base mass.evidence.pure)
      (laneRead_eval values valuesPure lane _ input))

/-- Extension by lane `lane`: keep the shared parameter, weighted by the lane's
delivered mass. The weighted draws are properly weighted for the lane's step. -/
@[macro_inline, trust_claim] def laneExtend (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyMeaning : Nonempty (Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) result
      body))
    (mass : PlateLaneMass source environment sharedType result encoding argumentType
      valuesMeasurable body)
    (lane : Shape.Index shape) :
    Encoded.ChurchWeightedStepAnswer source environment sharedType sharedType
      (plateStep values body lane) encoding where
  exhibit := weightedProgram (.ret (.var .head))
    ((laneWeight (environment := environment) (sharedType := sharedType)
        argumentType valuesMeasurable mass.exhibit lane).weaken sharedType).value
  ledger := mass.ledger
  holds := by
    obtain ⟨bodyInterpretation⟩ := bodyMeaning
    obtain ⟨_, satisfied, realizes⟩ := law_holds mass bodyInterpretation
    let step := plateStepInterpretation (environment := environment) (sharedType := sharedType)
        argumentType valuesMeasurable bodyInterpretation lane
    let draw : Interpretation (FirstOrderContext.cons sharedType environment) sharedType
        (.ret (.var .head)) :=
      Interpretation.ret _ (ValueMeasurable.var _ .head)
    let weight := (laneWeight (environment := environment) (sharedType := sharedType)
        argumentType valuesMeasurable mass.exhibit lane).weaken sharedType
    refine law_holds_of step
      ⟨⟦weightedInterpretation draw weight⟧.precomp _
        (Encoding.extend sharedType (inner := encoding)).measurable,
        fun parameter => ?_, ⟨weightedInterpretation draw weight, rfl⟩⟩
    obtain ⟨parameter, point⟩ := parameter
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    refine properlyWeighted_iff_lintegral.mpr
      ⟨(weightedInterpretation draw weight).probability _, fun function measurable => ?_⟩
    have massAt : laneMass bodyInterpretation valuesPure lane point
        (encoding.encode parameter) =
        ENNReal.finite ((laneWeight (environment := environment) (sharedType := sharedType)
            argumentType valuesMeasurable mass.exhibit lane).eval
          (point, encoding.encode parameter)) := by
      rw [laneWeight_eval]
      exact (ENNReal.one_mul _).symm.trans ((lintegral_const _ ENNReal.one).symm.trans
        ((satisfied ((parameter, point), lane)).trans (realizes ((parameter, point), lane)).symm))
    change _ = lintegral (⟦step⟧ (point, encoding.encode parameter)) function
    rw [plateStep_lintegral argumentType valuesMeasurable bodyInterpretation lane point _
      measurable, massAt]
    refine (congrArg (fun weighted => lintegral weighted
      (fun draw => ENNReal.mul (drawWeight draw) (function draw.1)))
      (weighted_apply draw weight (point, encoding.encode parameter))).trans ?_
    refine (lintegral_map _ _ _ (weighted_integrand_measurable measurable)).trans ?_
    refine (lintegral_dirac sharedType.space point (ENNRealMeasurable.comp
      (weighted_integrand_measurable measurable)
      (weighted_pair_measurable (FirstOrderContext.cons sharedType environment) sharedType weight
        (point, encoding.encode parameter)))).trans ?_
    change ENNReal.mul (ENNReal.finite (weight.eval (point, point, encoding.encode parameter)))
      (function point) = _
    rw [ChurchValue.weaken_eval]
    exact ENNReal.mul_comm _ _

/-- Lane `lane`'s mass under the shared parameter, as an answer: the body's
mass answer read at the lane. -/
@[macro_inline, trust_claim] def laneMassAnswer (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyMeaning : Nonempty (Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) result
      body))
    (mass : PlateLaneMass source environment sharedType result encoding argumentType
      valuesMeasurable body)
    (lane : Shape.Index shape) :
    Encoded.ChurchIntegralAnswer (Space.product source sharedType.space)
      (FirstOrderContext.cons sharedType environment) result .sfin
      (body.subst (laneRead values lane)) (fun _ => ENNReal.one)
      (Encoding.extend sharedType (inner := encoding)) where
  exhibit := laneWeight (environment := environment) (sharedType := sharedType)
    argumentType valuesMeasurable mass.exhibit lane
  ledger := mass.ledger
  holds := by
    obtain ⟨bodyInterpretation⟩ := bodyMeaning
    obtain ⟨_, satisfied, realizes⟩ := law_holds mass bodyInterpretation
    let interpretation := bodyInterpretation.subst _ _
      (laneRead_measurable argumentType valuesMeasurable lane)
    refine law_holds_of interpretation
      ⟨fun parameter => lintegral (⟦interpretation⟧
        ((Encoding.extend sharedType (inner := encoding)).encode parameter))
        (fun _ => ENNReal.one), fun _ => rfl, fun parameter => ?_⟩
    obtain ⟨parameter, point⟩ := parameter
    change ENNReal.finite ((laneWeight (environment := environment) (sharedType := sharedType)
        argumentType valuesMeasurable mass.exhibit lane).eval (point, encoding.encode parameter)) =
      lintegral (⟦bodyInterpretation⟧ (RePPL.Ch.Substitution.eval base (laneRead values lane) _
        (point, encoding.encode parameter))) (fun _ => ENNReal.one)
    rw [laneWeight_eval, laneRead_eval values valuesPure lane
      (laneRead_measurable argumentType valuesMeasurable lane).pure]
    exact ((satisfied ((parameter, point), lane)).trans
      (realizes ((parameter, point), lane)).symm).symm

/-- A probability program's density against a reference is its lift's: the
lift changes the grade, not the measure. It starts `plateChainDensity` at a
prior drawn as a probability program. -/
@[macro_inline, trust_claim] def liftedDensity {prior : context ⊢ Prob shared}
    {reference : Kernel source sharedType.space}
    (priorMeaning : Nonempty (Interpretation environment sharedType prior))
    (density : Encoded.ChurchDensityCodeAnswer source environment sharedType .prob prior
      reference encoding) :
    Encoded.ChurchDensityCodeAnswer source environment sharedType .sfin (.lift prior) reference
      encoding where
  exhibit := density.exhibit
  ledger := density.ledger
  holds := by
    obtain ⟨meaning⟩ := priorMeaning
    obtain ⟨witness, isDensity, realizes⟩ := law_holds density meaning
    exact law_holds_of meaning.lift ⟨witness, isDensity, realizes⟩

/-- The density of the chain over `lanes` against a reference, from the initial
program's density against it: each lane multiplies the density by the lane's
mass (`collapsed`). -/
@[trust_claim] def plateChainDensity (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    {body : Code (argument :: shared :: context) .sfin ty}
    (bodyMeaning : Nonempty (Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) result
      body))
    (mass : PlateLaneMass source environment sharedType result encoding argumentType
      valuesMeasurable body)
    {reference : Kernel source sharedType.space} :
    (lanes : List (Shape.Index shape)) → {initial : context ⊢ Measure shared} →
      Nonempty (Interpretation environment sharedType initial) →
      Encoded.ChurchDensityCodeAnswer source environment sharedType .sfin initial reference
        encoding →
      Encoded.ChurchDensityCodeAnswer source environment sharedType .sfin
        (chain initial (plateStep values body) lanes) reference encoding
  | [], _, _, density => density
  | lane :: lanes, _, initialMeaning, density =>
      plateChainDensity argumentType valuesMeasurable bodyMeaning mass lanes
        ⟨collapseInterpretation (chosen initialMeaning) ((chosen bodyMeaning).subst _ _
          (laneRead_measurable argumentType valuesMeasurable lane))⟩
        (collapsed initialMeaning ⟨(chosen bodyMeaning).subst _ _
          (laneRead_measurable argumentType valuesMeasurable lane)⟩ density
          (laneMassAnswer argumentType valuesMeasurable bodyMeaning mass lane))

variable (source environment sharedType encoding) in
/-- The refresh IBIS runs after each extension: at every prefix, a kernel that
leaves the next prefix invariant, given that prefix's interpretation. An MCMC
template on the shared parameter answers it. -/
@[trust_claim] abbrev PlateRefresh (prior : context ⊢ Measure shared)
    (values : (context, shared) ⊢ argument^shape)
    (body : Code (argument :: shared :: context) .sfin ty) :=
  ∀ t, t < (Shape.enumerate shape).length →
    Nonempty (Interpretation environment sharedType
      (prefixes prior (plateStep values body) (Shape.enumerate shape) (t + 1))) →
    Encoded.ChurchInvariantAnswer source environment sharedType
      (prefixes prior (plateStep values body) (Shape.enumerate shape) (t + 1)) encoding

/-- The move at prefix `t`: resample, extend by lane `t`, then the refresh when
there is one. -/
@[macro_inline, trust_claim] def plateMove {prior : context ⊢ Measure shared}
    {body : Code (argument :: shared :: context) .sfin ty}
    (initialMeaning : Nonempty (Interpretation environment sharedType prior))
    (stepMeaning : ∀ lane, Nonempty (Interpretation
      (FirstOrderContext.cons sharedType environment) sharedType (plateStep values body lane)))
    (extend : ∀ lane, Encoded.ChurchWeightedStepAnswer source environment sharedType sharedType
      (plateStep values body lane) encoding)
    (refresh : Option (PlateRefresh source environment sharedType encoding prior values body))
    (t : Nat) (bound : t < (Shape.enumerate shape).length) :
    Encoded.MoveAnswer source environment sharedType sharedType count
      (prefixes prior (plateStep values body) (Shape.enumerate shape) t)
      (prefixes prior (plateStep values body) (Shape.enumerate shape) (t + 1)) encoding :=
  match refresh with
  | none => prefixMove
      (initialMeaning.elim HigherOrder.FirstOrderInterpretation.ofInterpretation) extend t bound
  | some refresh => (prefixMove
      (initialMeaning.elim HigherOrder.FirstOrderInterpretation.ofInterpretation) extend t
      bound).andThen
      (rejuvenate (refresh t bound (prefix_interpreted initialMeaning stepMeaning (t + 1))))

/-- `ibis`: SMC over a plate's lanes with a shared parameter. The premises are
a properly weighted sampler for the prior, the body's mass at every
parameter, shared value and lane, and an optional refresh. Each move resamples,
extends by one lane, and refreshes when a refresh is given. The population is
properly weighted for the plate by `plate_chain`. -/
@[macro_inline, trust_claim] def ibis {prior : context ⊢ Measure shared}
    {body : Code (argument :: shared :: context) .sfin ty}
    (argumentType : FirstOrder argument)
    (valuesMeasurable : ValueMeasurable (FirstOrderContext.cons sharedType environment)
      (.tensor shape argumentType) values valuesPure)
    (priorMeaning : Nonempty (Interpretation environment sharedType prior))
    (first : Encoded.ChurchWeightedSamplerAnswer source environment sharedType prior encoding)
    (bodyMeaning : Nonempty (Interpretation
      (FirstOrderContext.cons argumentType (FirstOrderContext.cons sharedType environment)) result
      body))
    (mass : PlateLaneMass source environment sharedType result encoding argumentType
      valuesMeasurable body)
    (refresh : OptionalHole (PlateRefresh source environment sharedType encoding prior values
      body) := none)
    (nonempty : 0 < (Shape.enumerate shape).length := by decide) :
    Encoded.ChurchWeightedPopulationAnswer source environment sharedType count
      (Code.collapse prior (.vmap values body)) encoding :=
  let filter := Answer.retarget (prefixes_length prior (plateStep values body) _)
    (smcOver (prefixes prior (plateStep values body) (Shape.enumerate shape))
      (Shape.enumerate shape).length nonempty
      (Answer.retarget (prefixes_zero prior (plateStep values body) _).symm first)
      (plateMove priorMeaning
        (fun lane => ⟨plateStepInterpretation (environment := environment)
          (sharedType := sharedType) argumentType valuesMeasurable (chosen bodyMeaning) lane⟩)
        (laneExtend argumentType valuesMeasurable bodyMeaning mass) refresh))
  { exhibit := filter.exhibit
    ledger := filter.ledger
    holds := by
      obtain ⟨priorInterpretation⟩ := priorMeaning
      obtain ⟨bodyInterpretation⟩ := bodyMeaning
      let chainInterpretation := plateChainInterpretation argumentType valuesMeasurable
        bodyInterpretation (Shape.enumerate shape) priorInterpretation
      obtain ⟨delivered, invariant, realizes⟩ := law_holds filter chainInterpretation
      let plate := collapseInterpretation priorInterpretation
        (Interpretation.vmap argumentType valuesMeasurable bodyInterpretation)
      have same : ⟦plate⟧.precomp encoding.encode encoding.measurable =
          ⟦chainInterpretation⟧.precomp encoding.encode encoding.measurable := by
        apply Kernel.ext
        intro parameter
        rw [Kernel.precomp_apply, Kernel.precomp_apply, plate_chain argumentType valuesMeasurable
          bodyInterpretation priorInterpretation]
      refine law_holds_of plate ⟨delivered, ?_, realizes⟩
      rw [same]
      exact invariant }

end IBIS

end RePPL.Ag.Templates
