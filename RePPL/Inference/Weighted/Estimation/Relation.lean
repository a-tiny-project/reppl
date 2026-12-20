module

public import RePPL.Inference.Weighted.Estimation.Mass
public import RePPL.Inference.Exact.Integration.Relation
public import Probability.QuasiBorel.Probability.Coupling
meta import Trust.Claim

@[expose] public section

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

namespace RePPL.Inference.Weighted.Estimation.Relation

open RePPL.Ch
open Probability Probability.QuasiBorel Probability.Real
open RePPL.Inference.Exact.Integration.Relation (outcome)

/-- Scalar types, which an estimator keeps. -/
@[trust_claim] inductive Scalar : Syntax.Type.Ty → Prop
  | unit : Scalar .unit
  | bool : Scalar .bool
  | atom : Scalar .atom
  | nat : Scalar .nat
  | real (domain : Syntax.Type.Domain) : Scalar (.real domain)
  | index (shape : Syntax.Type.Shape) : Scalar (.index shape)

/-- How each position of a type is estimated. -/
@[trust_claim] inductive Role : Syntax.Type.Ty → Type
  | scalar {ty : Syntax.Type.Ty} : Scalar ty → Role ty
  | integral : Role outcome
  | product {left right : Syntax.Type.Ty} : Role left → Role right → Role (.product left right)
  | sum {left right : Syntax.Type.Ty} : Role left → Role right → Role (.sum left right)
  | arrow {argument result : Syntax.Type.Ty} : Role argument → Role result → Role (.arrow argument result)

/-- Roles for each type of a context. -/
@[trust_claim] inductive Roles : Syntax.Core.Ctx → Type
  | nil : Roles []
  | cons {ty : Syntax.Type.Ty} {context : Syntax.Core.Ctx} : Role ty → Roles context → Roles (ty :: context)

/-- Roles of judgments: an integral's body, and a draw of either grade that the
estimator samples at probability grade. -/
@[trust_claim] inductive JRole : Syntax.Core.Judgment → Type
  | val {ty : Syntax.Type.Ty} : Role ty → JRole (.val ty)
  | args {types : List Syntax.Type.Ty} : Roles types → JRole (.args types)
  | integral : JRole (.code .sfin .unit)
  | draw (grade : Syntax.Type.Grade) {ty : Syntax.Type.Ty} : Role ty → JRole (.code grade ty)

/-- An integral becomes a thunk of finite nonnegative draws. -/
@[reducible, trust_claim] def estimatorType : {ty : Syntax.Type.Ty} → Role ty → Syntax.Type.Ty
  | ty, .scalar _ => ty
  | _, .integral => .thunk .prob (.real .nonneg)
  | _, .product left right => .product (estimatorType left) (estimatorType right)
  | _, .sum left right => .sum (estimatorType left) (estimatorType right)
  | _, .arrow argument result => .arrow (estimatorType argument) (estimatorType result)

@[reducible, trust_claim] def estimatorContext :
    {context : Syntax.Core.Ctx} → Roles context → Syntax.Core.Ctx
  | _, .nil => []
  | _, .cons role roles => estimatorType role :: estimatorContext roles

/-- An integral's body becomes code for its draws, and a draw becomes a
probability draw at the estimated type. -/
@[reducible, trust_claim] def estimatorJudgment :
    {judgment : Syntax.Core.Judgment} → JRole judgment → Syntax.Core.Judgment
  | _, .val role => .val (estimatorType role)
  | _, .args roles => .args (estimatorContext roles)
  | _, .integral => .code .prob (.real .nonneg)
  | _, .draw _ role => .code .prob (estimatorType role)

/-- The estimator's logical relation between a value and its estimator. -/
@[trust_claim] def ERel :
    {ty : Syntax.Type.Ty} →
      (role : Role ty) →
      (Meaning.Space.Types.space ty).Carrier →
      (Meaning.Space.Types.space (estimatorType role)).Carrier →
      Prop
  | _, .scalar _, value, estimate => value = estimate
  | _, .integral, integral, estimate =>
      Measure.lintegral estimate.val.val ENNReal.finite =
        SFinite.mass (Meaning.Space.Types.space .unit) integral
  | _, .product left right, value, estimate =>
      ERel left value.1 estimate.1 ∧ ERel right value.2 estimate.2
  | _, .sum left right, value, estimate => Sum.LiftRel (ERel left) (ERel right) value estimate
  | _, .arrow argument result, function, estimate =>
      ∀ value image, ERel argument value image → ERel result (function value) (estimate image)

/-- Environments relate componentwise. -/
@[trust_claim] def EEnvRel :
    {context : Syntax.Core.Ctx} →
      (roles : Roles context) →
      (Meaning.Space.Types.environment context).Carrier →
      (Meaning.Space.Types.environment (estimatorContext roles)).Carrier →
      Prop
  | _, .nil, _, _ => True
  | _, .cons role roles, input, image => ERel role input.1 image.1 ∧ EEnvRel roles input.2 image.2

/-- A draw relates when some probability law reads as its source law and is
coupled with the estimator's law. -/
@[trust_claim] def EJRel :
    {judgment : Syntax.Core.Judgment} →
      (role : JRole judgment) →
      (Meaning.Space.Values.judgmentSpace judgment).Carrier →
      (Meaning.Space.Values.judgmentSpace (estimatorJudgment role)).Carrier →
      Prop
  | _, .val role, value, estimate => ERel role value estimate
  | _, .args roles, values, estimates => EEnvRel roles values estimates
  | _, .integral, law, estimate => ERel .integral law estimate
  | _, @JRole.draw grade ty role, law, estimate =>
      ∃ source : (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space ty)).Carrier,
        Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) law =
            Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty) source ∧
          Probability.Coupled (ERel role) source estimate

/-- The pairs of environments that the roles relate. -/
@[reducible, trust_claim] noncomputable def relatedEnvironments {context : Syntax.Core.Ctx}
    (roles : Roles context) : QuasiBorel.Space Meaning.Space.Types.randomSource :=
  Probability.Pairs (EEnvRel roles)

/-- Related environments go to related meanings. -/
@[trust_claim] def Pointwise {context : Syntax.Core.Ctx} (roles : Roles context)
    {judgment : Syntax.Core.Judgment} (role : JRole judgment)
    (source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Values.judgmentSpace judgment))
    (target : Hom (Meaning.Space.Types.environment (estimatorContext roles))
      (Meaning.Space.Values.judgmentSpace (estimatorJudgment role))) : Prop :=
  ∀ input image, EEnvRel roles input image → EJRel role (source input) (target image)

/-- A source meaning and an estimator meaning are related. A draw needs one
family of couplings over the related environments, whose source marginal reads
as the source law. Anything else relates pointwise. -/
@[trust_claim] def ERelated {context : Syntax.Core.Ctx} (roles : Roles context) :
    {judgment : Syntax.Core.Judgment} →
      (role : JRole judgment) →
      Hom (Meaning.Space.Types.environment context) (Meaning.Space.Values.judgmentSpace judgment) →
      Hom (Meaning.Space.Types.environment (estimatorContext roles))
        (Meaning.Space.Values.judgmentSpace (estimatorJudgment role)) →
      Prop
  | _, .val role, source, target => Pointwise roles (.val role) source target
  | _, .args types, source, target => Pointwise roles (.args types) source target
  | _, .integral, source, target => Pointwise roles .integral source target
  | _, @JRole.draw grade ty role, source, target =>
      ∃ draws : Hom (relatedEnvironments roles) (Probability.object (Meaning.Space.Types.space ty)),
        Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
              (Hom.comp source (Probability.Pairs.first _)) =
            Hom.comp (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)) draws ∧
          Nonempty
            (Probability.Coupling (ERel role) draws (Hom.comp target (Probability.Pairs.second _)))

/-- An integral relates to an estimator at every parameter exactly when the
estimator estimates its mass. -/
@[trust_claim] theorem integral_iff {X : QuasiBorel.Space Meaning.Space.Types.randomSource}
    (μ : Hom X (SFinite.object (Meaning.Space.Types.space .unit)))
    (e : Hom X (Probability.object (Meaning.Space.Types.space (.real .nonneg)))) :
    (∀ x, ERel .integral (μ x) (e x)) ↔ Mass.EstimatesMass μ e :=
  Iff.rfl

/-- A related pair of meanings relates pointwise. -/
@[trust_claim] theorem ERelated.pointwise {context : Syntax.Core.Ctx} {roles : Roles context}
    {judgment : Syntax.Core.Judgment} {role : JRole judgment}
    {source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Values.judgmentSpace judgment)}
    {target : Hom (Meaning.Space.Types.environment (estimatorContext roles))
      (Meaning.Space.Values.judgmentSpace (estimatorJudgment role))}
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

variable {context : Syntax.Core.Ctx} {roles : Roles context} {first result : Syntax.Type.Ty}

/-- A related value returns a related draw: the Dirac family. -/
@[trust_claim] theorem ERelated.ret {role : Role first}
    {value : Hom (Meaning.Space.Types.environment context) (Meaning.Space.Types.space first)}
    {estimate : Hom (Meaning.Space.Types.environment (estimatorContext roles))
      (Meaning.Space.Types.space (estimatorType role))}
    (related : ERelated roles (.val role) value estimate) :
    ERelated roles (.draw .prob role)
      (Hom.comp (Meaning.Space.Monad.Laws.unit .prob (Meaning.Space.Types.space first)) value)
      (Hom.comp
        (Meaning.Space.Monad.Laws.unit .prob (Meaning.Space.Types.space (estimatorType role)))
        estimate) :=
  ⟨Hom.comp (Probability.unit (Meaning.Space.Types.space first))
      (Hom.comp value (Probability.Pairs.first _)),
    rfl,
    ⟨Probability.Coupling.pure (Hom.comp value (Probability.Pairs.first _))
        (Hom.comp estimate (Probability.Pairs.second _)) fun pair => related _ _ pair.property⟩⟩

/-- A scalar draw whose laws agree at related environments is related under
the diagonal family. -/
@[trust_claim] theorem ERelated.same {ty : Syntax.Type.Ty} {scalar : Scalar ty}
    {source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space ty))}
    {estimate : Hom (Meaning.Space.Types.environment (estimatorContext roles))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space ty))}
    (agree : ∀ input image, EEnvRel roles input image → source input = estimate image) :
    ERelated roles (.draw .prob (.scalar scalar)) source estimate :=
  ⟨Hom.comp source (Probability.Pairs.first _), rfl,
    ⟨(Probability.Coupling.diagonal _).congr rfl (Hom.ext fun pair => agree _ _ pair.property)⟩⟩

/-- A drawn value extends a related environment; the pair of extended
environments is related. -/
@[trust_claim] noncomputable def extendRelated (role : Role first) (roles : Roles context) :
    Hom (QuasiBorel.Space.product (relatedEnvironments roles) (Probability.Pairs (ERel role)))
      (relatedEnvironments (.cons role roles)) :=
  Hom.subtypeLift
    (QuasiBorel.Space.pair
      (QuasiBorel.Space.pair (Hom.comp (Probability.Pairs.first _) (QuasiBorel.Space.second _ _))
        (Hom.comp (Probability.Pairs.first _) (QuasiBorel.Space.first _ _)))
      (QuasiBorel.Space.pair (Hom.comp (Probability.Pairs.second _) (QuasiBorel.Space.second _ _))
        (Hom.comp (Probability.Pairs.second _) (QuasiBorel.Space.first _ _))))
    _ fun point => ⟨point.2.property, point.1.property⟩

private theorem draws_eq {outer : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {roles' : Roles outer}
    {source : Hom (Meaning.Space.Types.environment outer)
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space ty))}
    {draws : Hom (relatedEnvironments roles') (Probability.object (Meaning.Space.Types.space ty))}
    (same : Hom.comp (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty))
        (Hom.comp source (Probability.Pairs.first _)) =
      Hom.comp (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space ty)) draws)
    (pair : (relatedEnvironments roles').Carrier) : source pair.val.1 = draws pair :=
  Meaning.Space.Monad.Laws.embed_injective .prob (Meaning.Space.Types.space ty)
    (congrArg (fun morphism => morphism pair) same)

/-- Related draws bound against related bodies give related draws. The joint
law binds the draw's coupling family against the body's, restricted to the
extended environments, so no coupling is chosen pointwise. -/
@[trust_claim] theorem ERelated.bind {role : Role first} {role' : Role result}
    {source : Hom (Meaning.Space.Types.environment context)
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space first))}
    {estimate : Hom (Meaning.Space.Types.environment (estimatorContext roles))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (estimatorType role)))}
    {body : Hom (Meaning.Space.Types.environment (first :: context))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result))}
    {bodyEstimate : Hom (Meaning.Space.Types.environment (estimatorContext (.cons role roles)))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (estimatorType role')))}
    (drawn : ERelated roles (.draw .prob role) source estimate)
    (continued : ERelated (.cons role roles) (.draw .prob role') body bodyEstimate) :
    ERelated roles (.draw .prob role') (Meaning.Space.Monad.Laws.sequence .prob .prob source body)
      (Meaning.Space.Monad.Laws.sequence .prob .prob estimate bodyEstimate) := by
  obtain ⟨draws, same, ⟨outer⟩⟩ := drawn
  obtain ⟨bodyDraws, bodySame, ⟨inner⟩⟩ := continued
  let kernel : Hom
      (QuasiBorel.Space.product (relatedEnvironments roles) (Meaning.Space.Types.space first))
      (Probability.object (Meaning.Space.Types.space result)) :=
    Hom.comp body
      (Hom.comp (QuasiBorel.Space.swap _ _)
        (QuasiBorel.Space.productMap (Probability.Pairs.first _) (Hom.identity _)))
  let estimateKernel : Hom
      (QuasiBorel.Space.product (relatedEnvironments roles)
        (Meaning.Space.Types.space (estimatorType role)))
      (Probability.object (Meaning.Space.Types.space (estimatorType role'))) :=
    Hom.comp bodyEstimate
      (Hom.comp (QuasiBorel.Space.swap _ _)
        (QuasiBorel.Space.productMap (Probability.Pairs.second _) (Hom.identity _)))
  refine ⟨Probability.bindContext draws kernel, ?_,
    ⟨(outer.bind (leftKernel := kernel) (rightKernel := estimateKernel)
          ((inner.comp (extendRelated role roles)).congr ?_ rfl)).congr
        rfl ?_⟩⟩
  · apply Hom.ext
    intro pair
    refine congrArg
      (fun law => Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space result) law) ?_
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

end RePPL.Inference.Weighted.Estimation.Relation
