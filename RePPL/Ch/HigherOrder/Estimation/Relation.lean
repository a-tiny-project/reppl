import RePPL.Ch.HigherOrder.Estimation.Mass
import RePPL.Ch.HigherOrder.Integration.Relation
import Problib.QuasiBorel.Probability.Coupling
import Trust.Claim

set_option autoImplicit false

/-!
# The estimator translation's types and relation

The estimator translation reads the integrator's image as a sampler. Each
opaque integral, a thunk of an s-finite law on `unit`, becomes a thunk of a
probability law on finite nonnegative reals whose mean is the integral.
Scalars stay as they are, and data and functions translate componentwise.

The type `outcome` is also the type of an ordinary s-finite thunk, so the type
alone does not say which positions are integrals. A role says it: `Role ty`
reads each position of `ty`, and only the `integral` role turns a thunk into an
estimator. Draws carry their own role, since an estimator samples them where
the integrator integrated them.

`ERel` relates a value of the image to its estimator:

- a scalar to itself;
- an integral to an estimator whose mean is the integral's mass;
- pairs and sums componentwise, and functions when they send related
  arguments to related results.

A draw relates to its estimator when the two laws are coupled under the role's
relation. In context the coupling is one family over the related
environments, a morphism, never a coupling chosen at each pair of
environments.
-/

namespace RePPL.Ch.HigherOrder.Estimation

open Problib Problib.QuasiBorel Problib.Real
open Integration (outcome)

/-- Scalar types, which an estimator keeps. -/
@[trust_claim] inductive Scalar : Ty → Prop
  | unit : Scalar .unit
  | bool : Scalar .bool
  | atom : Scalar .atom
  | nat : Scalar .nat
  | real : Scalar .real
  | nnreal : Scalar .nnreal
  | positive : Scalar .positive
  | unitInterval : Scalar .unitInterval
  | index (shape : Shape) : Scalar (.index shape)

/-- How each position of a type is estimated. -/
@[trust_claim] inductive Role : Ty → Type
  | scalar {ty : Ty} : Scalar ty → Role ty
  | integral : Role outcome
  | product {left right : Ty} : Role left → Role right → Role (.product left right)
  | sum {left right : Ty} : Role left → Role right → Role (.sum left right)
  | arrow {argument result : Ty} : Role argument → Role result → Role (.arrow argument result)

/-- Roles for each type of a context. -/
@[trust_claim] inductive Roles : Ctx → Type
  | nil : Roles []
  | cons {ty : Ty} {context : Ctx} : Role ty → Roles context → Roles (ty :: context)

/-- Roles of judgments: an integral's body, and a draw of either grade that the
estimator samples at probability grade. -/
@[trust_claim] inductive JRole : Judgment → Type
  | val {ty : Ty} : Role ty → JRole (.val ty)
  | args {types : List Ty} : Roles types → JRole (.args types)
  | integral : JRole (.code .sfin .unit)
  | draw (grade : Grade) {ty : Ty} : Role ty → JRole (.code grade ty)

/-- An integral becomes a thunk of finite nonnegative draws. -/
@[reducible, trust_claim] def estimatorType : {ty : Ty} → Role ty → Ty
  | ty, .scalar _ => ty
  | _, .integral => .thunk .prob .nnreal
  | _, .product left right => .product (estimatorType left) (estimatorType right)
  | _, .sum left right => .sum (estimatorType left) (estimatorType right)
  | _, .arrow argument result => .arrow (estimatorType argument) (estimatorType result)

@[reducible, trust_claim] def estimatorContext : {context : Ctx} → Roles context → Ctx
  | _, .nil => []
  | _, .cons role roles => estimatorType role :: estimatorContext roles

/-- An integral's body becomes code for its draws, and a draw becomes a
probability draw at the estimated type. -/
@[reducible, trust_claim] def estimatorJudgment : {judgment : Judgment} → JRole judgment → Judgment
  | _, .val role => .val (estimatorType role)
  | _, .args roles => .args (estimatorContext roles)
  | _, .integral => .code .prob .nnreal
  | _, .draw _ role => .code .prob (estimatorType role)

/-- The estimator's logical relation between a value and its estimator. -/
@[trust_claim] def ERel : {ty : Ty} → (role : Role ty) → (space ty).Carrier →
    (space (estimatorType role)).Carrier → Prop
  | _, .scalar _, value, estimate => value = estimate
  | _, .integral, integral, estimate =>
      Measure.lintegral estimate.val.val ENNReal.finite = SFinite.mass (space .unit) integral
  | _, .product left right, value, estimate =>
      ERel left value.1 estimate.1 ∧ ERel right value.2 estimate.2
  | _, .sum left right, value, estimate => Sum.LiftRel (ERel left) (ERel right) value estimate
  | _, .arrow argument result, function, estimate =>
      ∀ value image, ERel argument value image → ERel result (function value) (estimate image)

/-- Environments relate componentwise. -/
@[trust_claim] def EEnvRel : {context : Ctx} → (roles : Roles context) →
    (environment context).Carrier → (environment (estimatorContext roles)).Carrier → Prop
  | _, .nil, _, _ => True
  | _, .cons role roles, input, image => ERel role input.1 image.1 ∧ EEnvRel roles input.2 image.2

/-- A draw relates when some probability law reads as its source law and is
coupled with the estimator's law. -/
@[trust_claim] def EJRel : {judgment : Judgment} → (role : JRole judgment) →
    (judgmentSpace judgment).Carrier → (judgmentSpace (estimatorJudgment role)).Carrier → Prop
  | _, .val role, value, estimate => ERel role value estimate
  | _, .args roles, values, estimates => EEnvRel roles values estimates
  | _, .integral, law, estimate => ERel .integral law estimate
  | _, @JRole.draw grade ty role, law, estimate =>
      ∃ source : (laws .prob (space ty)).Carrier,
        Laws.embed grade (space ty) law = Laws.embed .prob (space ty) source ∧
          Probability.Coupled (ERel role) source estimate

/-- The pairs of environments that the roles relate. -/
@[reducible, trust_claim] noncomputable def relatedEnvironments {context : Ctx} (roles : Roles context) :
    QuasiBorel.Space randomSource :=
  Probability.Pairs (EEnvRel roles)

/-- Related environments go to related meanings. -/
@[trust_claim] def Pointwise {context : Ctx} (roles : Roles context) {judgment : Judgment}
    (role : JRole judgment) (source : Hom (environment context) (judgmentSpace judgment))
    (target : Hom (environment (estimatorContext roles)) (judgmentSpace (estimatorJudgment role))) :
    Prop :=
  ∀ input image, EEnvRel roles input image → EJRel role (source input) (target image)

/-- A source meaning and an estimator meaning are related. A draw needs one
family of couplings over the related environments, whose source marginal reads
as the source law. Anything else relates pointwise. -/
@[trust_claim] def ERelated {context : Ctx} (roles : Roles context) : {judgment : Judgment} →
    (role : JRole judgment) → Hom (environment context) (judgmentSpace judgment) →
    Hom (environment (estimatorContext roles)) (judgmentSpace (estimatorJudgment role)) → Prop
  | _, .val role, source, target => Pointwise roles (.val role) source target
  | _, .args types, source, target => Pointwise roles (.args types) source target
  | _, .integral, source, target => Pointwise roles .integral source target
  | _, @JRole.draw grade ty role, source, target =>
      ∃ draws : Hom (relatedEnvironments roles) (Probability.object (space ty)),
        Hom.comp (Laws.embed grade (space ty)) (Hom.comp source (Probability.Pairs.first _)) =
            Hom.comp (Laws.embed .prob (space ty)) draws ∧
          Nonempty (Probability.Coupling (ERel role) draws
            (Hom.comp target (Probability.Pairs.second _)))

/-- An integral relates to an estimator at every parameter exactly when the
estimator estimates its mass. -/
@[trust_claim] theorem integral_iff {X : QuasiBorel.Space randomSource}
    (μ : Hom X (SFinite.object (space .unit))) (e : Hom X (Probability.object (space .nnreal))) :
    (∀ x, ERel .integral (μ x) (e x)) ↔ EstimatesMass μ e :=
  Iff.rfl

/-- A related pair of meanings relates pointwise. -/
@[trust_claim] theorem ERelated.pointwise {context : Ctx} {roles : Roles context}
    {judgment : Judgment} {role : JRole judgment}
    {source : Hom (environment context) (judgmentSpace judgment)}
    {target : Hom (environment (estimatorContext roles)) (judgmentSpace (estimatorJudgment role))}
    (related : ERelated roles role source target) : Pointwise roles role source target := by
  cases role with
  | val _ => exact related
  | args _ => exact related
  | integral => exact related
  | draw grade role =>
      obtain ⟨draws, same, ⟨coupling⟩⟩ := related
      intro input image holds
      exact ⟨draws ⟨(input, image), holds⟩,
        congrArg (fun morphism => morphism ⟨(input, image), holds⟩) same,
        coupling.coupled ⟨(input, image), holds⟩⟩

section Families

variable {context : Ctx} {roles : Roles context} {first result : Ty}

/-- A related value returns a related draw: the Dirac family. -/
@[trust_claim] theorem ERelated.ret {role : Role first}
    {value : Hom (environment context) (space first)}
    {estimate : Hom (environment (estimatorContext roles)) (space (estimatorType role))}
    (related : ERelated roles (.val role) value estimate) :
    ERelated roles (.draw .prob role) (Hom.comp (Laws.unit .prob (space first)) value)
      (Hom.comp (Laws.unit .prob (space (estimatorType role))) estimate) :=
  ⟨Hom.comp (Probability.unit (space first)) (Hom.comp value (Probability.Pairs.first _)), rfl,
    ⟨Probability.Coupling.pure (Hom.comp value (Probability.Pairs.first _))
      (Hom.comp estimate (Probability.Pairs.second _)) fun pair => related _ _ pair.property⟩⟩

/-- A scalar draw whose laws agree at related environments is related under
the diagonal family. -/
@[trust_claim] theorem ERelated.same {ty : Ty} {scalar : Scalar ty}
    {source : Hom (environment context) (laws .prob (space ty))}
    {estimate : Hom (environment (estimatorContext roles)) (laws .prob (space ty))}
    (agree : ∀ input image, EEnvRel roles input image → source input = estimate image) :
    ERelated roles (.draw .prob (.scalar scalar)) source estimate :=
  ⟨Hom.comp source (Probability.Pairs.first _), rfl,
    ⟨(Probability.Coupling.diagonal _).congr rfl
      (Hom.ext fun pair => agree _ _ pair.property)⟩⟩

/-- A drawn value extends a related environment; the pair of extended
environments is related. -/
@[trust_claim] noncomputable def extendRelated (role : Role first) (roles : Roles context) :
    Hom (QuasiBorel.Space.product (relatedEnvironments roles) (Probability.Pairs (ERel role)))
      (relatedEnvironments (.cons role roles)) :=
  Hom.subtypeLift
    (QuasiBorel.Space.pair
      (QuasiBorel.Space.pair
        (Hom.comp (Probability.Pairs.first _) (QuasiBorel.Space.second _ _))
        (Hom.comp (Probability.Pairs.first _) (QuasiBorel.Space.first _ _)))
      (QuasiBorel.Space.pair
        (Hom.comp (Probability.Pairs.second _) (QuasiBorel.Space.second _ _))
        (Hom.comp (Probability.Pairs.second _) (QuasiBorel.Space.first _ _))))
    _ fun point => ⟨point.2.property, point.1.property⟩

private theorem draws_eq {outer : Ctx} {ty : Ty} {roles' : Roles outer}
    {source : Hom (environment outer) (laws .prob (space ty))}
    {draws : Hom (relatedEnvironments roles') (Probability.object (space ty))}
    (same : Hom.comp (Laws.embed .prob (space ty)) (Hom.comp source (Probability.Pairs.first _)) =
      Hom.comp (Laws.embed .prob (space ty)) draws)
    (pair : (relatedEnvironments roles').Carrier) : source pair.val.1 = draws pair :=
  Laws.embed_injective .prob (space ty) (congrArg (fun morphism => morphism pair) same)

/-- Related draws bound against related bodies give related draws. The joint
law binds the draw's coupling family against the body's, restricted to the
extended environments, so no coupling is chosen pointwise. -/
@[trust_claim] theorem ERelated.bind {role : Role first} {role' : Role result}
    {source : Hom (environment context) (laws .prob (space first))}
    {estimate : Hom (environment (estimatorContext roles)) (laws .prob (space (estimatorType role)))}
    {body : Hom (environment (first :: context)) (laws .prob (space result))}
    {bodyEstimate : Hom (environment (estimatorContext (.cons role roles)))
      (laws .prob (space (estimatorType role')))}
    (drawn : ERelated roles (.draw .prob role) source estimate)
    (continued : ERelated (.cons role roles) (.draw .prob role') body bodyEstimate) :
    ERelated roles (.draw .prob role') (Laws.sequence .prob .prob source body)
      (Laws.sequence .prob .prob estimate bodyEstimate) := by
  obtain ⟨draws, same, ⟨outer⟩⟩ := drawn
  obtain ⟨bodyDraws, bodySame, ⟨inner⟩⟩ := continued
  let kernel : Hom (QuasiBorel.Space.product (relatedEnvironments roles) (space first))
      (Probability.object (space result)) :=
    Hom.comp body (Hom.comp (QuasiBorel.Space.swap _ _)
      (QuasiBorel.Space.productMap (Probability.Pairs.first _) (Hom.identity _)))
  let estimateKernel : Hom (QuasiBorel.Space.product (relatedEnvironments roles)
      (space (estimatorType role))) (Probability.object (space (estimatorType role'))) :=
    Hom.comp bodyEstimate (Hom.comp (QuasiBorel.Space.swap _ _)
      (QuasiBorel.Space.productMap (Probability.Pairs.second _) (Hom.identity _)))
  refine ⟨Probability.bindContext draws kernel, ?_, ⟨(outer.bind (leftKernel := kernel)
    (rightKernel := estimateKernel) ((inner.comp (extendRelated role roles)).congr ?_ rfl)).congr
      rfl ?_⟩⟩
  · apply Hom.ext
    intro pair
    refine congrArg (fun law => Laws.embed .prob (space result) law) ?_
    show Probability.bindContext _ _ pair.val.1 = Probability.bindContext draws kernel pair
    rw [Probability.bindContext_apply, Probability.bindContext_apply, ← draws_eq same]
    rfl
  · apply Hom.ext
    intro point
    exact (draws_eq bodySame (extendRelated role roles point)).symm
  · apply Hom.ext
    intro pair
    show _ = Probability.bindContext _ _ pair.val.2
    rw [Probability.bindContext_apply, Probability.bindContext_apply]
    rfl

end Families

end RePPL.Ch.HigherOrder.Estimation
