module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.SMC
public import RePPL.Ch.Meaning.Safe.WeightQuotient
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.Density.Densities.Jacobian
public import Probability.Measure.Integral.Lebesgue.AlmostEverywhere
public import RePPL.Inference.SMC.Step
public import RePPL.Inference.Weighted.Unit
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # SMCP3 as a move between target programs

An SMCP3 move carries a population from a target `π` over `X` to a target `π'`
over `Y`. Each lane draws an auxiliary `u ~ K(x)`, maps `(x, u)` to `(y, v)` by
a transform `F`, keeps `y`, and multiplies its weight by

  w(x, u) = π'(y) L(v | y) / (π(x) K(u | x)).

`K`, `L` and `F` are Church code, and every factor of `w` is the exhibit of a
density answer: `π` and `π'` against their references, `K` and `L` against
theirs. `L` is a density and a law: the move never runs it.

The template asks two obligations of its caller beyond the four density
answers. `preserves` is the change of variables: `F` carries the product of the
references of `π` and `K` to the product of the references of `π'` and `L`. A
bijection whose Jacobian is one between Lebesgue references, or a bijection
between counting references, satisfies it. `support` says the numerator
vanishes where the denominator does, at almost every point of the source
references, so the quotient is the density ratio almost everywhere. A source
density with a null set of zeros, such as `Uniform` scored by its draw, meets
it.

`smcp3` is the move at one reference: both targets have a density against it,
and `forward` and `backward` are programs over the
context whose densities are the unit against their own laws, so the caller
names `forward`, `backward`, `F` and the reference, and `derive` answers the
rest. Both default to the unit draw, for a map that needs no auxiliary
randomness. GenJAX's `change` and GenParticleFilters'
`pf_move_reweight!` with one proposal are this move.

A map that changes volume, such as `F(x, u) = (2x, u)` at Lebesgue references,
carries a Jacobian `J`, and the weight becomes `J(x, u) π'(y) L(v | y) / (π(x)
K(u | x))`. `smcp3JacobianMove` takes `J` as code beside `F`, and
`preserves` then asks `F` to carry the source references weighted by `J` to
the target references, so a wrong `J` leaves it false. The one-reference
`smcp3Jacobian` asks a Jacobian request about `F` instead, whose answer is the
code for `J` and that change of variables, and `derive` answers it for affine
maps. `smcp3_law` is the one proof behind both forms: `smcp3Move` is its case
`J = 1`.

`smcp3Move` concludes in `MoveAnswer π π'` through `propagate`: the lane
program is the weighted sampler `bind K (ret (F₁, w))`, and its sequential
equation is `smcp3_lintegral`. That sampler is the SMC step at `K`'s unit-weight
draws with `w` as a returned numerator (`smcp3_lawRefines`), so `smcp3_law` is
`smcStepCode_law` with `smcp3_lintegral` as the SMC step equation.
-/
set_option autoImplicit false

namespace RePPL.Inference.SMC.SMCP3

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Inference
open RePPL.Inference.Density.Densities.Jacobian RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning.Measurable.WeightQuotient Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution

/-! ### The measure-level equation -/
section Measure

variable {X U Y V : Type} {spaceX : Space X} {spaceU : Space U} {spaceY : Space Y}
  {spaceV : Space V}

/-- The SMCP3 sequential equation. The source is a density against `refX`, the
forward kernel a density against `refU`, the target a density against `refY`,
and the backward law a density against `refV` of unit mass. When `F` carries
`refX ⊗ refU`, weighted by the Jacobian `J`, to `refY ⊗ refV`, and the weight
balances the four densities and `J` at almost every point, the source bound
through the weighted forward kernel is the target. Almost every point is read
in turn: almost every `x` under `refX`, then almost every `u` under `refU x`.
The balance can fail where the source density vanishes and the target density
does not, so long as that set is null. `J` enters only under integrals it is
the factor of, so it needs no measurability of its own. -/
theorem smcp3_lintegral {source : Measure spaceX} {refX : Measure spaceX}
    {sourceDensity : X → ENNReal} (sourceDensityMeasurable : ENNRealMeasurable spaceX sourceDensity)
    (sourceIsDensity : source = refX.withDensity sourceDensity) {forward : Kernel spaceX spaceU}
    (forwardFinite : Kernel.IsSFinite forward) {refU : X → Measure spaceU}
    {forwardDensity : X → U → ENNReal}
    (forwardDensityMeasurable : ∀ x, ENNRealMeasurable spaceU (forwardDensity x))
    (forwardIsDensity : ∀ x, forward x = (refU x).withDensity (forwardDensity x))
    {target : Measure spaceY} {refY : Measure spaceY} {targetDensity : Y → ENNReal}
    (targetDensityMeasurable : ENNRealMeasurable spaceY targetDensity)
    (targetIsDensity : target = refY.withDensity targetDensity) {refV : Y → Measure spaceV}
    {backwardDensity : Y → V → ENNReal}
    (backwardDensityMeasurable : ENNRealMeasurable (Space.product spaceY spaceV)
      (fun pair => backwardDensity pair.1 pair.2))
    (backwardMass : ∀ y, lintegral (refV y) (backwardDensity y) = ENNReal.one)
    {transform : X × U → Y × V}
    (transformMeasurable : MeasurableMap (Space.product spaceX spaceU) (Space.product spaceY spaceV)
      transform)
    {weight : X × U → ENNReal}
    (weightMeasurable : ENNRealMeasurable (Space.product spaceX spaceU) weight)
    {jacobian : X × U → ENNReal}
    (balance : refX.AE fun x =>
      (refU x).AE fun u =>
        ENNReal.mul (sourceDensity x) (ENNReal.mul (forwardDensity x u) (weight (x, u))) =
          ENNReal.mul (jacobian (x, u))
            (ENNReal.mul (targetDensity (transform (x, u)).1)
              (backwardDensity (transform (x, u)).1 (transform (x, u)).2)))
    (preserves : ∀ function,
      ENNRealMeasurable (Space.product spaceY spaceV) function →
        lintegral refX (fun x =>
            lintegral (refU x)
              (fun u => ENNReal.mul (jacobian (x, u)) (function (transform (x, u))))) =
          lintegral refY (fun y => lintegral (refV y) (fun v => function (y, v))))
    {function : Y → ENNReal} (functionMeasurable : ENNRealMeasurable spaceY function) :
    lintegral source (fun x =>
        lintegral (forward x)
          (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      lintegral target function := by
  have integrandMeasurable : ENNRealMeasurable (Space.product spaceX spaceU)
      (fun pair => ENNReal.mul (weight pair) (function (transform pair).1)) :=
    ENNRealMeasurable.mul weightMeasurable
      (functionMeasurable.comp
        (MeasurableMap.comp (Space.first_measurable spaceY spaceV) transformMeasurable))
  have sectionMeasurable : ∀ x,
      ENNRealMeasurable spaceU
        (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1)) := fun x =>
          integrandMeasurable.comp (Space.pair_measurable (MeasurableMap.constant spaceU spaceX x)
            (MeasurableMap.identity spaceU))
  have backwardSection : ∀ y, ENNRealMeasurable spaceV (backwardDensity y) := fun y =>
    backwardDensityMeasurable.comp (Space.pair_measurable (MeasurableMap.constant spaceV spaceY y)
      (MeasurableMap.identity spaceV))
  have jointMeasurable : ENNRealMeasurable (Space.product spaceY spaceV) (fun pair =>
    ENNReal.mul (ENNReal.mul (targetDensity pair.1) (backwardDensity pair.1 pair.2))
      (function pair.1)) :=
    ENNRealMeasurable.mul
      (ENNRealMeasurable.mul (targetDensityMeasurable.comp (Space.first_measurable _ _))
        backwardDensityMeasurable)
      (functionMeasurable.comp (Space.first_measurable _ _))
  rw [sourceIsDensity,
    lintegral_withDensity _ sourceDensityMeasurable
      (Kernel.lintegral_measurable_joint forward forwardFinite
        (function := fun x u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))
        integrandMeasurable)]
  have inner : refX.AEEq
      (fun x =>
        ENNReal.mul (sourceDensity x)
          (lintegral (forward x)
            (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))))
      (fun x =>
        lintegral (refU x) (fun u =>
          ENNReal.mul (jacobian (x, u))
            (ENNReal.mul
              (ENNReal.mul (targetDensity (transform (x, u)).1)
                (backwardDensity (transform (x, u)).1 (transform (x, u)).2))
              (function (transform (x, u)).1)))) := by
    refine Measure.AE.mono balance fun x balanced => ?_
    show ENNReal.mul (sourceDensity x)
        (lintegral (forward x)
          (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) = _
    rw [forwardIsDensity x,
      lintegral_withDensity _ (forwardDensityMeasurable x) (sectionMeasurable x),
      ← lintegral_smul _ _
        (ENNRealMeasurable.mul (forwardDensityMeasurable x) (sectionMeasurable x))]
    apply lintegral_congr_ae
    refine Measure.AE.mono balanced fun u balancedAt => ?_
    show ENNReal.mul (sourceDensity x)
        (ENNReal.mul (forwardDensity x u)
          (ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      ENNReal.mul (jacobian (x, u))
        (ENNReal.mul
          (ENNReal.mul (targetDensity (transform (x, u)).1)
            (backwardDensity (transform (x, u)).1 (transform (x, u)).2))
          (function (transform (x, u)).1))
    rw [← ENNReal.mul_assoc (forwardDensity x u), ← ENNReal.mul_assoc (sourceDensity x), balancedAt,
      ENNReal.mul_assoc (jacobian (x, u))]
  rw [lintegral_congr_ae inner, preserves _ jointMeasurable, targetIsDensity,
    lintegral_withDensity _ targetDensityMeasurable functionMeasurable]
  apply lintegral_congr
  intro y
  have reorder : ∀ v,
      ENNReal.mul (ENNReal.mul (targetDensity y) (backwardDensity y v)) (function y) =
        ENNReal.mul (ENNReal.mul (targetDensity y) (function y)) (backwardDensity y v) := by
    intro v
    rw [ENNReal.mul_assoc, ENNReal.mul_comm (backwardDensity y v), ← ENNReal.mul_assoc]
  rw [lintegral_congr _ reorder, lintegral_smul _ _ (backwardSection y), backwardMass y,
    ENNReal.mul_one]

/-- The SMCP3 sequential equation on quasi-Borel s-finite laws at arbitrary spaces. -/
theorem smcp3_qbs_lintegral {spaceX spaceU spaceY spaceV : Probability.QuasiBorel.Space.{0, 0}
      Probability.QuasiBorel.SFinite.realSource}
    {source refX : Probability.QuasiBorel.SFinite.Law spaceX}
    {sourceDensity : Probability.QuasiBorel.Hom spaceX Probability.QuasiBorel.SFinite.weightSpace}
    (sourceIsDensity : source = Probability.QuasiBorel.SFinite.weight sourceDensity refX)
    {forward : Probability.QuasiBorel.Hom spaceX (Probability.QuasiBorel.SFinite.object spaceU)}
    {refU : spaceX.Carrier → Probability.QuasiBorel.SFinite.Law spaceU}
    {forwardDensity : spaceX.Carrier →
      Probability.QuasiBorel.Hom spaceU Probability.QuasiBorel.SFinite.weightSpace}
    (forwardIsDensity : ∀ x,
      forward x = Probability.QuasiBorel.SFinite.weight (forwardDensity x) (refU x))
    {target refY : Probability.QuasiBorel.SFinite.Law spaceY}
    {targetDensity : Probability.QuasiBorel.Hom spaceY Probability.QuasiBorel.SFinite.weightSpace}
    (targetIsDensity : target = Probability.QuasiBorel.SFinite.weight targetDensity refY)
    {refV : spaceY.Carrier → Probability.QuasiBorel.SFinite.Law spaceV}
    {backwardDensity : Probability.QuasiBorel.Hom
      (Probability.QuasiBorel.Space.product spaceY spaceV)
      Probability.QuasiBorel.SFinite.weightSpace}
    (backwardMass : ∀ y,
      lintegral (refV y).val (fun v => backwardDensity (y, v)) = ENNReal.one)
    {transform : Probability.QuasiBorel.Hom (Probability.QuasiBorel.Space.product spaceX spaceU)
      (Probability.QuasiBorel.Space.product spaceY spaceV)}
    {weight : Probability.QuasiBorel.Hom (Probability.QuasiBorel.Space.product spaceX spaceU)
      Probability.QuasiBorel.SFinite.weightSpace}
    {jacobian : spaceX.Carrier × spaceU.Carrier → ENNReal}
    (balance : refX.val.AE fun x =>
      (refU x).val.AE fun u =>
        ENNReal.mul (sourceDensity x) (ENNReal.mul (forwardDensity x u) (weight (x, u))) =
          ENNReal.mul (jacobian (x, u))
            (ENNReal.mul (targetDensity (transform (x, u)).1)
              (backwardDensity ((transform (x, u)).1, (transform (x, u)).2))))
    (preserves : ∀ function,
      ENNRealMeasurable
        (Probability.QuasiBorel.Space.product spaceY spaceV).toMeasurable function →
        lintegral refX.val (fun x =>
            lintegral (refU x).val
              (fun u => ENNReal.mul (jacobian (x, u)) (function (transform (x, u))))) =
          lintegral refY.val (fun y => lintegral (refV y).val (fun v => function (y, v))))
    {function : Probability.QuasiBorel.Hom spaceY Probability.QuasiBorel.SFinite.weightSpace} :
    lintegral source.val (fun x =>
        lintegral (forward x).val
          (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      lintegral target.val function := by
  have sourceVal : source.val = refX.val.withDensity sourceDensity :=
    (congrArg (fun law => law.val) sourceIsDensity).trans
      (Probability.QuasiBorel.SFinite.weight_val sourceDensity refX)
  have sourceMeasurable : ENNRealMeasurable spaceX.toMeasurable sourceDensity :=
    Probability.QuasiBorel.SFinite.weight_measurable sourceDensity
  have forwardMeasurable : ∀ x, ENNRealMeasurable spaceU.toMeasurable (forwardDensity x) := fun x =>
    Probability.QuasiBorel.SFinite.weight_measurable (forwardDensity x)
  have forwardVal : ∀ x, (forward x).val = (refU x).val.withDensity (forwardDensity x) := fun x =>
    (congrArg (fun law => law.val) (forwardIsDensity x)).trans
      (Probability.QuasiBorel.SFinite.weight_val (forwardDensity x) (refU x))
  have targetVal : target.val = refY.val.withDensity targetDensity :=
    (congrArg (fun law => law.val) targetIsDensity).trans
      (Probability.QuasiBorel.SFinite.weight_val targetDensity refY)
  have targetMeasurable : ENNRealMeasurable spaceY.toMeasurable targetDensity :=
    Probability.QuasiBorel.SFinite.weight_measurable targetDensity
  have backwardSection : ∀ y, ENNRealMeasurable spaceV.toMeasurable
      (fun v => backwardDensity (y, v)) := fun y =>
    (Probability.QuasiBorel.SFinite.weight_measurable backwardDensity).comp
      (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Hom.constant spaceV spaceY y)
        (Probability.QuasiBorel.Hom.identity spaceV)).toMeasurable
  let integrand : Probability.QuasiBorel.Hom (Probability.QuasiBorel.Space.product spaceX spaceU)
      Probability.QuasiBorel.SFinite.weightSpace :=
    Probability.QuasiBorel.Hom.comp Probability.QuasiBorel.SFinite.weightMul
      (Probability.QuasiBorel.Space.pair weight
        (Probability.QuasiBorel.Hom.comp function
          (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.Space.first spaceY spaceV)
            transform)))
  have sectionMeasurable : ∀ x, ENNRealMeasurable spaceU.toMeasurable
      (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1)) := fun x =>
    (Probability.QuasiBorel.SFinite.weight_measurable integrand).comp
      (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Hom.constant spaceU spaceX x)
        (Probability.QuasiBorel.Hom.identity spaceU)).toMeasurable
  have outerMeasurable : ENNRealMeasurable spaceX.toMeasurable
      (fun x => lintegral (forward x).val
        (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) := by
    have eqIntegral : (fun x => lintegral (forward x).val
        (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.SFinite.integral spaceU)
        (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.curry integrand) forward) := by
      funext x
      change _ = Probability.QuasiBorel.SFinite.integral spaceU
        (Probability.QuasiBorel.Space.curry integrand x, forward x)
      rw [Probability.QuasiBorel.SFinite.integral_apply]
      rfl
    rw [eqIntegral]
    exact Probability.QuasiBorel.SFinite.weight_measurable _
  have jointMeasurable : ENNRealMeasurable
      (Probability.QuasiBorel.Space.product spaceY spaceV).toMeasurable (fun pair =>
        ENNReal.mul (ENNReal.mul (targetDensity pair.1) (backwardDensity pair))
          (function pair.1)) :=
    ENNRealMeasurable.mul
      (ENNRealMeasurable.mul
        (targetMeasurable.comp (Probability.QuasiBorel.Space.first spaceY spaceV).toMeasurable)
        (Probability.QuasiBorel.SFinite.weight_measurable backwardDensity))
      ((Probability.QuasiBorel.SFinite.weight_measurable function).comp
        (Probability.QuasiBorel.Space.first spaceY spaceV).toMeasurable)
  rw [sourceVal, lintegral_withDensity _ sourceMeasurable outerMeasurable]
  have inner : refX.val.AEEq
      (fun x =>
        ENNReal.mul (sourceDensity x)
          (lintegral (forward x).val
            (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))))
      (fun x =>
        lintegral (refU x).val (fun u =>
          ENNReal.mul (jacobian (x, u))
            (ENNReal.mul
              (ENNReal.mul (targetDensity (transform (x, u)).1)
                (backwardDensity (transform (x, u))))
              (function (transform (x, u)).1)))) := by
    refine Measure.AE.mono balance fun x balanced => ?_
    show ENNReal.mul (sourceDensity x)
        (lintegral (forward x).val
          (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) = _
    rw [forwardVal x, lintegral_withDensity _ (forwardMeasurable x) (sectionMeasurable x),
      ← lintegral_smul _ _ (ENNRealMeasurable.mul (forwardMeasurable x) (sectionMeasurable x))]
    apply lintegral_congr_ae
    refine Measure.AE.mono balanced fun u balancedAt => ?_
    show ENNReal.mul (sourceDensity x)
        (ENNReal.mul (forwardDensity x u)
          (ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      ENNReal.mul (jacobian (x, u))
        (ENNReal.mul
          (ENNReal.mul (targetDensity (transform (x, u)).1)
            (backwardDensity (transform (x, u))))
          (function (transform (x, u)).1))
    rw [← ENNReal.mul_assoc (forwardDensity x u), ← ENNReal.mul_assoc (sourceDensity x), balancedAt,
      ENNReal.mul_assoc (jacobian (x, u))]
    rfl
  rw [lintegral_congr_ae inner, preserves _ jointMeasurable, targetVal,
    lintegral_withDensity _ targetMeasurable
      (Probability.QuasiBorel.SFinite.weight_measurable function)]
  apply lintegral_congr
  intro y
  have reorder : ∀ v,
      ENNReal.mul (ENNReal.mul (targetDensity y) (backwardDensity (y, v))) (function y) =
        ENNReal.mul (ENNReal.mul (targetDensity y) (function y)) (backwardDensity (y, v)) := by
    intro v
    rw [ENNReal.mul_assoc, ENNReal.mul_comm (backwardDensity (y, v)), ← ENNReal.mul_assoc]
  rw [lintegral_congr _ reorder, lintegral_smul _ _ (backwardSection y), backwardMass y,
    ENNReal.mul_one]

end Measure

/-! ### Church values under substitution -/
section Values

variable {context : Ctx}

/-- The quotient of two nonnegative values as `Code.weightQuotient`, returning `0`
where the denominator is zero. -/
def quotientCode (numerator denominator : Val context (.real .nonneg)) : Val context (.real .nonneg) :=
  Code.weightQuotient numerator Renaming.id denominator

private theorem binaryMul_apply
    (left right : (Ch.Meaning.Space.Types.space (.real .nonneg)).Carrier) :
    Ch.Meaning.Space.Operations.binaryValue (.mul (d := .nonneg) (e := .nonneg) rfl) (left, right) =
      NNReal.mul left right :=
  NNReal.ext (by unfold Ch.Meaning.Space.Operations.binaryValue; rfl)

theorem quotientCode_safe {numerator denominator : Val context (.real .nonneg)}
    (numeratorSafe : Ch.Meaning.Safe numerator Probability.Measure.Set.univ)
    (denominatorSafe : Ch.Meaning.Safe denominator Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (quotientCode numerator denominator) Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.WeightQuotient.safe numeratorSafe denominatorSafe

theorem quotientCode_meaning {numerator denominator : Val context (.real .nonneg)}
    (numeratorSafe : Ch.Meaning.Safe numerator Probability.Measure.Set.univ)
    (denominatorSafe : Ch.Meaning.Safe denominator Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning (quotientCode numerator denominator)
        (quotientCode_safe numeratorSafe denominatorSafe) input =
      NNReal.div (Ch.Meaning.Safe.Meaning.meaning numerator numeratorSafe input)
        (Ch.Meaning.Safe.Meaning.meaning denominator denominatorSafe input) :=
  Ch.Meaning.Safe.WeightQuotient.meaning_div numerator Renaming.id denominator
    (quotientCode_safe numeratorSafe denominatorSafe) numeratorSafe denominatorSafe input input
    (fun _ => rfl)

theorem quotientCode_balance {numerator denominator : Val context (.real .nonneg)}
    (numeratorSafe : Ch.Meaning.Safe numerator Probability.Measure.Set.univ)
    (denominatorSafe : Ch.Meaning.Safe denominator Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (support : Ch.Meaning.Safe.Meaning.meaning denominator denominatorSafe input = NNReal.zero →
      Ch.Meaning.Safe.Meaning.meaning numerator numeratorSafe input = NNReal.zero) :
    ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning denominator denominatorSafe input))
        (.finite (Ch.Meaning.Safe.Meaning.meaning (quotientCode numerator denominator)
          (quotientCode_safe numeratorSafe denominatorSafe) input)) =
      .finite (Ch.Meaning.Safe.Meaning.meaning numerator numeratorSafe input) := by
  rw [quotientCode_meaning numeratorSafe denominatorSafe, ENNReal.finite_mul_finite]
  by_cases zero : Ch.Meaning.Safe.Meaning.meaning denominator denominatorSafe input = NNReal.zero
  · rw [zero, support zero, NNReal.zero_mul]
  · exact congrArg ENNReal.finite (NNReal.mul_div_cancel _ zero)

variable {source target : Ctx} {sourceEnvironment : FirstOrderContext source}
  {targetEnvironment : FirstOrderContext target} {ty : Ty} {result : FirstOrder ty}

/-- A delivered value read through a measurable substitution. -/
def substValue (delivered : ChurchValue sourceEnvironment result)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    ChurchValue targetEnvironment result where
  value := delivered.value.subst substitution
  evidence :=
    ⟨_,
      ValueMeasurable.subst delivered.evidence.measurable substitution
        (fun boundVar => measurable.pure boundVar) (fun boundVar => measurable.measurable boundVar)⟩

theorem substValue_eval (delivered : ChurchValue sourceEnvironment result)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (input : Env base target) :
    (substValue delivered substitution measurable).eval input =
      delivered.eval (substitution.eval base (fun boundVar => measurable.pure boundVar) input) :=
  eval_subst_pure _ _ _ _ input

variable {environment : FirstOrderContext context}

/-- The quotient of two delivered nonnegative values, as `Code.weightQuotient`.
It returns `0` where the denominator is zero, and the move claims nothing
there: the denominator is the forward densities at the forward draws, whose
zero set is null under those draws. -/
def quotientValue (numerator denominator : ChurchValue environment (.real .nonneg)) :
    ChurchValue environment (.real .nonneg) where
  value := quotientCode numerator.value denominator.value
  evidence :=
    ⟨_,
      weightQuotient_measurable numerator.evidence.measurable Renaming.id
        denominator.evidence.measurable⟩

theorem quotientValue_eval (numerator denominator : ChurchValue environment (.real .nonneg))
    (input : Env base context) :
    (quotientValue numerator denominator).eval input =
      NNReal.ofReal (div (numerator.eval input).val (denominator.eval input).val) :=
  (Code.weightQuotient_eval _ _ _ _ numerator.evidence.pure denominator.evidence.pure input).trans
    (by rw [Renaming.eval_id]; rfl)

/-- The quotient times its denominator is its numerator where the denominator
is positive, and wherever the numerator vanishes with it. -/
theorem quotientValue_balance (numerator denominator : ChurchValue environment (.real .nonneg))
    (input : Env base context)
    (support : denominator.eval input = NNReal.zero → numerator.eval input = NNReal.zero) :
    ENNReal.mul (.finite (denominator.eval input))
        (.finite ((quotientValue numerator denominator).eval input)) =
      .finite (numerator.eval input) := by
  erw [quotientValue_eval, ENNReal.finite_mul_finite]
  by_cases zero : denominator.eval input = NNReal.zero
  · rw [support zero, zero, NNReal.zero_mul]
  · have quotient : NNReal.ofReal (div (numerator.eval input).val (denominator.eval input).val) =
        NNReal.div (numerator.eval input) (denominator.eval input) := by
      apply NNReal.ext
      erw [NNReal.toReal_div]
      exact NNReal.toReal_ofReal
        (div_nonnegative (numerator.eval input).property (denominator.eval input).property)
    erw [quotient, NNReal.mul_div_cancel _ zero]

end Values
/-! ### The weight as Church code -/

section Weight

section LawWeight

variable {context : Ctx} {current next auxiliary reverse : Ty}

/-- Read a program over the new value at the transformed point: the new value
is the transform's first component. -/
def nextSubstitution (transform : (context, current, auxiliary) ⊢ next × reverse) :
    RePPL.Ch.Syntax.Binding.Substitution (next :: context) (auxiliary :: current :: context)
  | _, .head => ch% transform.1
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- Read a program over the new value and the backward auxiliary at the
transformed point. -/
def backwardSubstitution (transform : (context, current, auxiliary) ⊢ next × reverse) :
    RePPL.Ch.Syntax.Binding.Substitution (reverse :: next :: context)
      (auxiliary :: current :: context)
  | _, .head => ch% transform.2
  | _, .tail .head => ch% transform.1
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

theorem nextSubstitution_safe {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (next :: context) ty),
      Ch.Meaning.Safe (nextSubstitution transform boundVar) Probability.Measure.Set.univ
  | _, .head => Ch.Meaning.Safe.projectFirst transformSafe
  | _, .tail _ => Ch.Meaning.Safe.var _

theorem backwardSubstitution_safe {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (reverse :: next :: context) ty),
      Ch.Meaning.Safe (backwardSubstitution transform boundVar) Probability.Measure.Set.univ
  | _, .head => Ch.Meaning.Safe.projectSecond transformSafe
  | _, .tail .head => Ch.Meaning.Safe.projectFirst transformSafe
  | _, .tail (.tail _) => Ch.Meaning.Safe.var _

theorem nextSubstitution_agreement {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment (auxiliary :: current :: context)).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (next :: context) ty),
      Ch.Meaning.Safe.Meaning.meaning (nextSubstitution transform boundVar)
          (nextSubstitution_safe transformSafe boundVar) input =
        Ch.Meaning.Space.Types.lookup boundVar
          ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2)
  | _, .head => Ch.Meaning.Safe.Rules.projectFirst_apply transform _ transformSafe input
  | _, .tail _ => Ch.Meaning.Safe.Values.var_apply _ _ input

theorem backwardSubstitution_agreement {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment (auxiliary :: current :: context)).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (reverse :: next :: context) ty),
      Ch.Meaning.Safe.Meaning.meaning (backwardSubstitution transform boundVar)
          (backwardSubstitution_safe transformSafe boundVar) input =
        Ch.Meaning.Space.Types.lookup boundVar
          ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).2,
            (Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2)
  | _, .head => Ch.Meaning.Safe.Rules.projectSecond_apply transform _ transformSafe input
  | _, .tail .head => Ch.Meaning.Safe.Rules.projectFirst_apply transform _ transformSafe input
  | _, .tail (.tail _) => Ch.Meaning.Safe.Values.var_apply _ _ input

/-- The weight's numerator as plain Church value code: `π'(y) L(v | y)`. -/
def smcp3NumeratorVal (secondDensity : Val (next :: context) (.real .nonneg))
    (backwardDensity : Val (reverse :: next :: context) (.real .nonneg))
    (transform : (context, current, auxiliary) ⊢ next × reverse) :
    Val (auxiliary :: current :: context) (.real .nonneg) :=
  let target := secondDensity.subst (nextSubstitution transform)
  let backward := backwardDensity.subst (backwardSubstitution transform)
  ch% target * backward

theorem smcp3NumeratorVal_safe {secondDensity : Val (next :: context) (.real .nonneg)}
    {backwardDensity : Val (reverse :: next :: context) (.real .nonneg)}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (secondSafe : Ch.Meaning.Safe secondDensity Probability.Measure.Set.univ)
    (backwardSafe : Ch.Meaning.Safe backwardDensity Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (smcp3NumeratorVal secondDensity backwardDensity transform)
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
    (Ch.Meaning.Safe.subst secondDensity (nextSubstitution transform)
      (nextSubstitution_safe transformSafe) secondSafe)
    (Ch.Meaning.Safe.subst backwardDensity (backwardSubstitution transform)
      (backwardSubstitution_safe transformSafe) backwardSafe)

theorem smcp3NumeratorVal_meaning {secondDensity : Val (next :: context) (.real .nonneg)}
    {backwardDensity : Val (reverse :: next :: context) (.real .nonneg)}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (secondSafe : Ch.Meaning.Safe secondDensity Probability.Measure.Set.univ)
    (backwardSafe : Ch.Meaning.Safe backwardDensity Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment (auxiliary :: current :: context)).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning (smcp3NumeratorVal secondDensity backwardDensity transform)
        (smcp3NumeratorVal_safe secondSafe backwardSafe transformSafe) input =
      NNReal.mul
        (Ch.Meaning.Safe.Meaning.meaning secondDensity secondSafe
          ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2))
        (Ch.Meaning.Safe.Meaning.meaning backwardDensity backwardSafe
          ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).2,
            (Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2)) := by
  let subNextSafe := Ch.Meaning.Safe.subst secondDensity (nextSubstitution transform)
    (nextSubstitution_safe transformSafe) secondSafe
  let subBackSafe := Ch.Meaning.Safe.subst backwardDensity (backwardSubstitution transform)
    (backwardSubstitution_safe transformSafe) backwardSafe
  erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ subNextSafe subBackSafe, binaryMul_apply,
    Ch.Meaning.Safe.Meaning.subst_at secondDensity secondSafe (nextSubstitution transform)
      (nextSubstitution_safe transformSafe) subNextSafe input _
      (nextSubstitution_agreement transformSafe input),
    Ch.Meaning.Safe.Meaning.subst_at backwardDensity backwardSafe (backwardSubstitution transform)
      (backwardSubstitution_safe transformSafe) subBackSafe input _
      (backwardSubstitution_agreement transformSafe input)]

/-- The weight's denominator as plain Church value code: `π(x) K(u | x)`. -/
def smcp3DenominatorVal (firstDensity : Val (current :: context) (.real .nonneg))
    (forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)) :
    Val (auxiliary :: current :: context) (.real .nonneg) := ch% aux ⊢ firstDensity * forwardDensity

theorem smcp3DenominatorVal_safe {firstDensity : Val (current :: context) (.real .nonneg)}
    {forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)}
    (firstSafe : Ch.Meaning.Safe firstDensity Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forwardDensity Probability.Measure.Set.univ) :
    Ch.Meaning.Safe (smcp3DenominatorVal (auxiliary := auxiliary) firstDensity forwardDensity)
      Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
    (Ch.Meaning.Safe.rename _ _ firstSafe) forwardSafe

theorem smcp3DenominatorVal_meaning {firstDensity : Val (current :: context) (.real .nonneg)}
    {forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)}
    (firstSafe : Ch.Meaning.Safe firstDensity Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forwardDensity Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment (auxiliary :: current :: context)).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning
        (smcp3DenominatorVal (auxiliary := auxiliary) firstDensity forwardDensity)
        (smcp3DenominatorVal_safe firstSafe forwardSafe) input =
      NNReal.mul
        (Ch.Meaning.Safe.Meaning.meaning firstDensity firstSafe (input.2.1, input.2.2))
        (Ch.Meaning.Safe.Meaning.meaning forwardDensity forwardSafe input) := by
  erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ (Ch.Meaning.Safe.rename _ _ firstSafe)
      forwardSafe, binaryMul_apply,
    Ch.Meaning.Safe.Meaning.weaken firstDensity firstSafe _ input.1 input.2]
  rfl

/-- The SMCP3 weight `π'(y) L(v | y) / (π(x) K(u | x))` at `(y, v) = F(x, u)`. -/
def smcp3WeightVal (firstDensity : Val (current :: context) (.real .nonneg))
    (secondDensity : Val (next :: context) (.real .nonneg))
    (forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg))
    (backwardDensity : Val (reverse :: next :: context) (.real .nonneg))
    (transform : (context, current, auxiliary) ⊢ next × reverse) :
    Val (auxiliary :: current :: context) (.real .nonneg) :=
  quotientCode (smcp3NumeratorVal secondDensity backwardDensity transform)
    (smcp3DenominatorVal firstDensity forwardDensity)

theorem smcp3WeightVal_safe {firstDensity : Val (current :: context) (.real .nonneg)}
    {secondDensity : Val (next :: context) (.real .nonneg)}
    {forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)}
    {backwardDensity : Val (reverse :: next :: context) (.real .nonneg)}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (firstSafe : Ch.Meaning.Safe firstDensity Probability.Measure.Set.univ)
    (secondSafe : Ch.Meaning.Safe secondDensity Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forwardDensity Probability.Measure.Set.univ)
    (backwardSafe : Ch.Meaning.Safe backwardDensity Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ) :
    Ch.Meaning.Safe
        (smcp3WeightVal firstDensity secondDensity forwardDensity backwardDensity transform)
        Probability.Measure.Set.univ :=
  quotientCode_safe (smcp3NumeratorVal_safe secondSafe backwardSafe transformSafe)
    (smcp3DenominatorVal_safe firstSafe forwardSafe)

theorem smcp3WeightVal_balance {firstDensity : Val (current :: context) (.real .nonneg)}
    {secondDensity : Val (next :: context) (.real .nonneg)}
    {forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)}
    {backwardDensity : Val (reverse :: next :: context) (.real .nonneg)}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (firstSafe : Ch.Meaning.Safe firstDensity Probability.Measure.Set.univ)
    (secondSafe : Ch.Meaning.Safe secondDensity Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forwardDensity Probability.Measure.Set.univ)
    (backwardSafe : Ch.Meaning.Safe backwardDensity Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment (auxiliary :: current :: context)).Carrier)
    (support : NNReal.mul
          (Ch.Meaning.Safe.Meaning.meaning firstDensity firstSafe (input.2.1, input.2.2))
          (Ch.Meaning.Safe.Meaning.meaning forwardDensity forwardSafe input) = NNReal.zero →
      NNReal.mul
          (Ch.Meaning.Safe.Meaning.meaning secondDensity secondSafe
            ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2))
          (Ch.Meaning.Safe.Meaning.meaning backwardDensity backwardSafe
            ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).2,
              (Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1,
              input.2.2)) = NNReal.zero) :
    ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning firstDensity firstSafe (input.2.1, input.2.2)))
        (ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning forwardDensity forwardSafe input))
          (.finite (Ch.Meaning.Safe.Meaning.meaning
            (smcp3WeightVal firstDensity secondDensity forwardDensity backwardDensity transform)
            (smcp3WeightVal_safe firstSafe secondSafe forwardSafe backwardSafe transformSafe)
            input))) =
      ENNReal.mul
        (.finite (Ch.Meaning.Safe.Meaning.meaning secondDensity secondSafe
          ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2)))
        (.finite (Ch.Meaning.Safe.Meaning.meaning backwardDensity backwardSafe
          ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).2,
            (Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2))) := by
  have balanced := quotientCode_balance
    (smcp3NumeratorVal_safe secondSafe backwardSafe transformSafe)
    (smcp3DenominatorVal_safe firstSafe forwardSafe) input (by
      rw [smcp3DenominatorVal_meaning firstSafe forwardSafe,
        smcp3NumeratorVal_meaning secondSafe backwardSafe transformSafe]
      exact support)
  rw [smcp3DenominatorVal_meaning firstSafe forwardSafe,
    smcp3NumeratorVal_meaning secondSafe backwardSafe transformSafe] at balanced
  rw [← ENNReal.mul_assoc (.finite _), ENNReal.finite_mul_finite]
  exact balanced

/-- The SMCP3 weight with a Jacobian as plain Church value code:
`J(x, u) π'(y) L(v | y) / (π(x) K(u | x))` at `(y, v) = F(x, u)`. -/
def smcp3JacobianWeightVal (firstDensity : Val (current :: context) (.real .nonneg))
    (secondDensity : Val (next :: context) (.real .nonneg))
    (forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg))
    (backwardDensity : Val (reverse :: next :: context) (.real .nonneg))
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (jacobian : Val (auxiliary :: current :: context) (.real .nonneg)) :
    Val (auxiliary :: current :: context) (.real .nonneg) :=
  quotientCode
    (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) rfl) jacobian
      (smcp3NumeratorVal secondDensity backwardDensity transform))
    (smcp3DenominatorVal firstDensity forwardDensity)

theorem smcp3JacobianWeightVal_safe {firstDensity : Val (current :: context) (.real .nonneg)}
    {secondDensity : Val (next :: context) (.real .nonneg)}
    {forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)}
    {backwardDensity : Val (reverse :: next :: context) (.real .nonneg)}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    {jacobian : Val (auxiliary :: current :: context) (.real .nonneg)}
    (firstSafe : Ch.Meaning.Safe firstDensity Probability.Measure.Set.univ)
    (secondSafe : Ch.Meaning.Safe secondDensity Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forwardDensity Probability.Measure.Set.univ)
    (backwardSafe : Ch.Meaning.Safe backwardDensity Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (jacobianSafe : Ch.Meaning.Safe jacobian Probability.Measure.Set.univ) :
    Ch.Meaning.Safe
        (smcp3JacobianWeightVal firstDensity secondDensity forwardDensity backwardDensity transform
          jacobian)
        Probability.Measure.Set.univ :=
  quotientCode_safe
    (Ch.Meaning.Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl) jacobianSafe
      (smcp3NumeratorVal_safe secondSafe backwardSafe transformSafe))
    (smcp3DenominatorVal_safe firstSafe forwardSafe)

theorem smcp3JacobianWeightVal_balance {firstDensity : Val (current :: context) (.real .nonneg)}
    {secondDensity : Val (next :: context) (.real .nonneg)}
    {forwardDensity : Val (auxiliary :: current :: context) (.real .nonneg)}
    {backwardDensity : Val (reverse :: next :: context) (.real .nonneg)}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    {jacobian : Val (auxiliary :: current :: context) (.real .nonneg)}
    (firstSafe : Ch.Meaning.Safe firstDensity Probability.Measure.Set.univ)
    (secondSafe : Ch.Meaning.Safe secondDensity Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forwardDensity Probability.Measure.Set.univ)
    (backwardSafe : Ch.Meaning.Safe backwardDensity Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (jacobianSafe : Ch.Meaning.Safe jacobian Probability.Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment (auxiliary :: current :: context)).Carrier)
    (support : NNReal.mul
          (Ch.Meaning.Safe.Meaning.meaning firstDensity firstSafe (input.2.1, input.2.2))
          (Ch.Meaning.Safe.Meaning.meaning forwardDensity forwardSafe input) = NNReal.zero →
      NNReal.mul (Ch.Meaning.Safe.Meaning.meaning jacobian jacobianSafe input)
          (NNReal.mul
            (Ch.Meaning.Safe.Meaning.meaning secondDensity secondSafe
              ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2))
            (Ch.Meaning.Safe.Meaning.meaning backwardDensity backwardSafe
              ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).2,
                (Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1,
                input.2.2))) = NNReal.zero) :
    ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning firstDensity firstSafe (input.2.1, input.2.2)))
        (ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning forwardDensity forwardSafe input))
          (.finite (Ch.Meaning.Safe.Meaning.meaning
            (smcp3JacobianWeightVal firstDensity secondDensity forwardDensity backwardDensity
              transform jacobian)
            (smcp3JacobianWeightVal_safe firstSafe secondSafe forwardSafe backwardSafe transformSafe
              jacobianSafe)
            input))) =
      ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning jacobian jacobianSafe input))
        (ENNReal.mul
          (.finite (Ch.Meaning.Safe.Meaning.meaning secondDensity secondSafe
            ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2)))
          (.finite (Ch.Meaning.Safe.Meaning.meaning backwardDensity backwardSafe
            ((Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).2,
              (Ch.Meaning.Safe.Meaning.meaning transform transformSafe input).1, input.2.2)))) := by
  have numSafe := smcp3NumeratorVal_safe secondSafe backwardSafe transformSafe
  have mulSafe := Ch.Meaning.Safe.binary (.mul (d := .nonneg) (e := .nonneg) rfl) jacobianSafe numSafe
  have balanced := quotientCode_balance mulSafe (smcp3DenominatorVal_safe firstSafe forwardSafe)
    input (by
      rw [smcp3DenominatorVal_meaning firstSafe forwardSafe]
      erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ jacobianSafe numSafe, binaryMul_apply,
        smcp3NumeratorVal_meaning secondSafe backwardSafe transformSafe]
      exact support)
  rw [smcp3DenominatorVal_meaning firstSafe forwardSafe] at balanced
  erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ jacobianSafe numSafe, binaryMul_apply,
    smcp3NumeratorVal_meaning secondSafe backwardSafe transformSafe] at balanced
  rw [← ENNReal.mul_assoc (.finite _), ENNReal.finite_mul_finite]
  exact balanced

end LawWeight

variable {context : Ctx} (environment : FirstOrderContext context)
  {current next auxiliary reverse : Ty} (currentType : FirstOrder current)
  (nextType : FirstOrder next) (auxiliaryType : FirstOrder auxiliary)
  (reverseType : FirstOrder reverse)

theorem nextSubstitution_measurable
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType)) :
    MeasurableSubstitution (FirstOrderContext.cons nextType environment)
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (nextSubstitution transform.value) where
  pure := fun boundVar => by
    cases boundVar with
    | head =>
        exact (Bool.and_eq_true _ _).mpr
          ⟨nextType.total, (Bool.and_eq_true _ _).mpr ⟨reverseType.total, transform.evidence.pure⟩⟩
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact ValueMeasurable.fst (rightType := reverseType) transform.evidence.measurable
    | tail boundVar =>
        exact ValueMeasurable.var
          (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
          (.tail (.tail boundVar))

theorem backwardSubstitution_measurable
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType)) :
    MeasurableSubstitution
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (backwardSubstitution transform.value) where
  pure := fun boundVar => by
    rcases boundVar with _ | _ | boundVar
    · exact (Bool.and_eq_true _ _).mpr
        ⟨nextType.total, (Bool.and_eq_true _ _).mpr ⟨reverseType.total, transform.evidence.pure⟩⟩
    · exact (Bool.and_eq_true _ _).mpr
        ⟨nextType.total, (Bool.and_eq_true _ _).mpr ⟨reverseType.total, transform.evidence.pure⟩⟩
    · exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    rcases boundVar with _ | _ | boundVar
    · exact ValueMeasurable.snd (leftType := nextType) transform.evidence.measurable
    · exact ValueMeasurable.fst (rightType := reverseType) transform.evidence.measurable
    · exact ValueMeasurable.var
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (.tail (.tail boundVar))

theorem nextSubstitution_eval
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (images : ∀ {ty : Ty} (boundVar : Var (next :: context) ty),
      Pure (nextSubstitution transform.value boundVar)) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (nextSubstitution transform.value) images
        (auxiliaryValue, value, input) =
      ((transform.eval (auxiliaryValue, value, input)).1, input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  rcases boundVar with _ | boundVar
  · show Phrase.eval base (Val.fst transform.value) _ _ = _
    simp only [phrase_eval, ChurchValue.eval, Var.get]
  · show Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
    simp only [phrase_eval, Var.get]

theorem backwardSubstitution_eval
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (images : ∀ {ty : Ty} (boundVar : Var (reverse :: next :: context) ty),
      Pure (backwardSubstitution transform.value boundVar)) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (backwardSubstitution transform.value) images
        (auxiliaryValue, value, input) =
      ((transform.eval (auxiliaryValue, value, input)).2,
        (transform.eval (auxiliaryValue, value, input)).1, input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  rcases boundVar with _ | _ | boundVar
  · show Phrase.eval base (Val.snd transform.value) _ _ = _
    simp only [phrase_eval, ChurchValue.eval, Var.get]
  · show Phrase.eval base (Val.fst transform.value) _ _ = _
    simp only [phrase_eval, ChurchValue.eval, Var.get]
  · show Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
    simp only [phrase_eval, Var.get]

/-- The weight's numerator: the next target's density at the new value, times
the backward density of the backward auxiliary. -/
def smcp3Numerator
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) (.real .nonneg))
    (backwardDensity : ChurchValue
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (.real .nonneg))
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType)) :
    ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
  (substValue secondDensity (nextSubstitution transform.value)
      (nextSubstitution_measurable environment currentType nextType auxiliaryType reverseType
        transform)).mul
    (substValue backwardDensity (backwardSubstitution transform.value)
      (backwardSubstitution_measurable environment currentType nextType auxiliaryType reverseType
        transform))

/-- The weight's denominator: the current target's density at the lane's value,
times the forward density of the forward auxiliary. -/
def smcp3Denominator
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (forwardDensity : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg)) :
    ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
  (firstDensity.weaken auxiliaryType).mul forwardDensity

/-- The SMCP3 weight `π'(y) L(v | y) / (π(x) K(u | x))` at `(y, v) = F(x, u)`. -/
def smcp3Weight
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) (.real .nonneg))
    (forwardDensity : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (backwardDensity : ChurchValue
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (.real .nonneg))
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType)) :
    ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
  quotientValue
    (smcp3Numerator environment currentType nextType auxiliaryType reverseType secondDensity
      backwardDensity transform)
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity)

theorem smcp3Numerator_eval
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) (.real .nonneg))
    (backwardDensity : ChurchValue
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (.real .nonneg))
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context) :
    (smcp3Numerator environment currentType nextType auxiliaryType reverseType secondDensity
          backwardDensity transform).eval
        (auxiliaryValue, value, input) =
      NNReal.mul (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input))
        (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
          (transform.eval (auxiliaryValue, value, input)).1, input)) := by
  rw [smcp3Numerator, ChurchValue.mul_eval, substValue_eval, substValue_eval,
    nextSubstitution_eval environment currentType nextType auxiliaryType reverseType,
    backwardSubstitution_eval environment currentType nextType auxiliaryType reverseType]

theorem smcp3Denominator_eval
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (forwardDensity : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context) :
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity).eval
        (auxiliaryValue, value, input) =
      NNReal.mul (firstDensity.eval (value, input))
        (forwardDensity.eval (auxiliaryValue, value, input)) := by
  rw [smcp3Denominator, ChurchValue.mul_eval, ChurchValue.weaken_eval]

/-- The weight balances the four densities wherever the numerator vanishes with
the denominator. -/
theorem smcp3Weight_balance
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) (.real .nonneg))
    (forwardDensity : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (backwardDensity : ChurchValue
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (.real .nonneg))
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (support : NNReal.mul (firstDensity.eval (value, input))
          (forwardDensity.eval (auxiliaryValue, value, input)) = NNReal.zero →
      NNReal.mul (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input))
          (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
            (transform.eval (auxiliaryValue, value, input)).1, input)) = NNReal.zero) :
    ENNReal.mul (.finite (firstDensity.eval (value, input)))
        (ENNReal.mul (.finite (forwardDensity.eval (auxiliaryValue, value, input)))
          (.finite
            ((smcp3Weight environment currentType nextType auxiliaryType reverseType firstDensity
                secondDensity forwardDensity backwardDensity transform).eval
              (auxiliaryValue, value, input)))) =
      ENNReal.mul
        (.finite (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input)))
        (.finite (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
          (transform.eval (auxiliaryValue, value, input)).1, input))) := by
  erw [← ENNReal.mul_assoc, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite,
    ← smcp3Denominator_eval environment currentType auxiliaryType,
    ← smcp3Numerator_eval environment currentType nextType auxiliaryType reverseType]
  apply quotientValue_balance
  rw [smcp3Denominator_eval, smcp3Numerator_eval]
  exact support

/-- The SMCP3 weight for a map with a Jacobian,
`J(x, u) π'(y) L(v | y) / (π(x) K(u | x))` at `(y, v) = F(x, u)`. -/
def smcp3JacobianWeight
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) (.real .nonneg))
    (forwardDensity : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (backwardDensity : ChurchValue
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (.real .nonneg))
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (jacobian : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg)) :
    ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) :=
  quotientValue
    (jacobian.mul (smcp3Numerator environment currentType nextType auxiliaryType reverseType
      secondDensity backwardDensity transform))
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity)

/-- The weight with a Jacobian balances the four densities and the Jacobian
wherever the numerator vanishes with the denominator. -/
theorem smcp3JacobianWeight_balance
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) (.real .nonneg))
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) (.real .nonneg))
    (forwardDensity : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (backwardDensity : ChurchValue
      (FirstOrderContext.cons reverseType (FirstOrderContext.cons nextType environment))
      (.real .nonneg))
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (jacobian : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (support : NNReal.mul (firstDensity.eval (value, input))
          (forwardDensity.eval (auxiliaryValue, value, input)) = NNReal.zero →
      NNReal.mul (jacobian.eval (auxiliaryValue, value, input))
          (NNReal.mul
            (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input))
            (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
              (transform.eval (auxiliaryValue, value, input)).1, input))) = NNReal.zero) :
    ENNReal.mul (.finite (firstDensity.eval (value, input)))
        (ENNReal.mul (.finite (forwardDensity.eval (auxiliaryValue, value, input)))
          (.finite
            ((smcp3JacobianWeight environment currentType nextType auxiliaryType reverseType
                firstDensity secondDensity forwardDensity backwardDensity transform jacobian).eval
              (auxiliaryValue, value, input)))) =
      ENNReal.mul (.finite (jacobian.eval (auxiliaryValue, value, input)))
        (ENNReal.mul
          (.finite (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input)))
          (.finite (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
            (transform.eval (auxiliaryValue, value, input)).1, input)))) := by
  have balanced :=
    quotientValue_balance
      (jacobian.mul (smcp3Numerator environment currentType nextType auxiliaryType reverseType
        secondDensity backwardDensity transform))
      (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity)
      (auxiliaryValue, value, input) (by
        rw [smcp3Denominator_eval, ChurchValue.mul_eval, smcp3Numerator_eval]
        exact support)
  rw [smcp3Denominator_eval, ChurchValue.mul_eval, smcp3Numerator_eval] at balanced
  rw [← ENNReal.mul_assoc (.finite (firstDensity.eval (value, input)))]
  erw [ENNReal.finite_mul_finite]
  exact balanced

end Weight
/-! ### The weighted sampler -/

section Sampler

variable {context : Ctx} {current next auxiliary reverse : Ty}

/-- The SMCP3 lane step: draw the forward auxiliary, then return the transform's
new value with the weight. -/
def smcp3Sampler (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (weight : (context, current, auxiliary) ⊢ ℝ≥0) : (context, current) ⊢ Prob (next × ℝ≥0) :=
  ch% do
    let auxiliary ← forward
    return (transform.1, weight)

/-- The SMCP3 lane sampler is the same SMC step on laws, with no carriers asked of
the context. -/
@[trust_claim] theorem smcp3_lawRefines (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (weight : (context, current, auxiliary) ⊢ ℝ≥0) :
    Meaning.Rewrite.LawRefines
      (Weighted.Estimators.Step.smcStepCode (.bind forward (.ret Code.unitDraw)) (.ret weight)
        (.fst transform))
      (smcp3Sampler forward transform weight) :=
  Weighted.Estimators.Step.smcStepCode_value_lawRefines forward weight (.fst transform)

end Sampler
/-! ### The move -/

section LawMove

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)
open Density.Law (densityAt sectionWeight target_eq)
open Exact.Law.Continuous.Law (Scalar)

def smcp3ScalarVal {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)} {ty : Ty}
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space ty)} {grade : Grade}
    {program : Code context grade ty}
    (density : Core.Law.LawAnswer (densityAt encode ty reference) program) :
    Val (ty :: context) (.real .nonneg) :=
  (density.exhibit : Scalar (ty :: context)).value

theorem smcp3Scalar_safe {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)} {ty : Ty}
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space ty)} {grade : Grade}
    {program : Code context grade ty}
    (density : Core.Law.LawAnswer (densityAt encode ty reference) program) :
    Ch.Meaning.Safe (smcp3ScalarVal density) Probability.Measure.Set.univ :=
  (density.exhibit : Scalar (ty :: context)).safe

theorem smcp3Scalar_realizes {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)} {ty : Ty}
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space ty)} {grade : Grade}
    {program : Code context grade ty}
    (density : Core.Law.LawAnswer (densityAt encode ty reference) program)
    (x : X.Carrier) (value : (Types.space ty).Carrier) :
    ENNReal.finite (meaning (smcp3ScalarVal density) (smcp3Scalar_safe density)
        (value, encode x)) =
      sectionWeight density.witness x value :=
  density.realization x value

/-- Any sequential integral equation for `smcp3Sampler` gives the `SFinite`
step-barycenter equation needed by `SMC.Templates.propagateAt`. -/
theorem smcp3_stepBarycenter_of_lintegral {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)}
    {firstGrade secondGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) .prob auxiliary}
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    {weight : (context, current, auxiliary) ⊢ ℝ≥0}
    (firstSafe : Ch.Meaning.Safe first Probability.Measure.Set.univ)
    (secondSafe : Ch.Meaning.Safe second Probability.Measure.Set.univ)
    (forwardSafe : Ch.Meaning.Safe forward Probability.Measure.Set.univ)
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (lintegralEq : ∀ x (function : (Types.space next).Carrier → ENNReal),
      ENNRealMeasurable (Types.space next).toMeasurable function →
        lintegral (Monad.Laws.embed firstGrade (Types.space current)
            (meaning first firstSafe (encode x))).val (fun value =>
          lintegral (Monad.Laws.embed .prob (Types.space auxiliary)
              (meaning forward forwardSafe (value, encode x))).val (fun auxiliaryValue =>
            ENNReal.mul (.finite (meaning weight weightSafe (auxiliaryValue, value, encode x)))
              (function (meaning transform transformSafe (auxiliaryValue, value, encode x)).1))) =
          lintegral (Monad.Laws.embed secondGrade (Types.space next)
            (meaning second secondSafe (encode x))).val function) :
    ∃ samplerSafe : Ch.Meaning.Safe (smcp3Sampler forward transform weight)
        Probability.Measure.Set.univ,
      ∀ x,
        Probability.QuasiBorel.SFinite.bind
            (Monad.Laws.embed firstGrade (Types.space current)
              (meaning first firstSafe (encode x)))
            (Probability.QuasiBorel.SFinite.stepBarycenter
              (Weighted.ComposeQBS.weightedSteps samplerSafe (encode x))) =
          Monad.Laws.embed secondGrade (Types.space next)
            (meaning second secondSafe (encode x)) := by
  let samplerSafe : Ch.Meaning.Safe (smcp3Sampler forward transform weight)
      Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.bind forwardSafe
      (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.projectFirst transformSafe)
        weightSafe))
  refine ⟨samplerSafe, fun x => ?_⟩
  apply Probability.QuasiBorel.SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro function functionMeas
  let test := Probability.QuasiBorel.SFinite.measurableTest functionMeas
  rw [Probability.QuasiBorel.SFinite.bind_val,
    Measure.lintegral_bind _ _ functionMeas]
  refine (lintegral_congr _ fun value => ?_).trans (lintegralEq x function functionMeas)
  have stepEq :
      Probability.QuasiBorel.SFinite.bind
          (Probability.QuasiBorel.SFinite.ofProbability
            (meaning (smcp3Sampler forward transform weight) samplerSafe (value, encode x)))
          (Probability.QuasiBorel.SFinite.weightedLane (Types.space next)) =
        Probability.QuasiBorel.SFinite.bind
          (Monad.Laws.embed .prob (Types.space auxiliary)
            (meaning forward forwardSafe (value, encode x)))
          (Hom.comp (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))
            (Probability.QuasiBorel.Space.pair
              (Hom.comp (Probability.QuasiBorel.Space.first _ _)
                (Hom.comp (meaning transform transformSafe)
                  (Probability.QuasiBorel.Space.pair (Hom.identity _)
                    (Hom.constant _ _ (value, encode x)))))
              (Hom.comp (meaning weight weightSafe)
                (Probability.QuasiBorel.Space.pair (Hom.identity _)
                  (Hom.constant _ _ (value, encode x)))))) := by
    erw [Ch.Meaning.Safe.Meaning.bind_apply_everywhere _ _ _ forwardSafe
        (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.projectFirst transformSafe)
          weightSafe)),
      Monad.Laws.sequence_apply, Probability.QuasiBorel.SFinite.ofProbability_bind,
      Probability.QuasiBorel.SFinite.bind_assoc]
    refine Probability.QuasiBorel.SFinite.bind_congr rfl fun auxValue => ?_
    change Probability.QuasiBorel.SFinite.bind
        (Probability.QuasiBorel.SFinite.ofProbability
          (meaning (Code.ret (Phrase.pair (Phrase.projectFirst transform) weight))
            (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.projectFirst transformSafe)
              weightSafe))
            (auxValue, value, encode x)))
        (Probability.QuasiBorel.SFinite.weightedLane (Types.space next)) = _
    erw [Ch.Meaning.Safe.Rules.ret_everywhere_of _ _
        (Ch.Meaning.Safe.pair (Ch.Meaning.Safe.projectFirst transformSafe) weightSafe),
      Probability.QuasiBorel.SFinite.ofProbability_pure, Probability.QuasiBorel.SFinite.pure_bind,
      Ch.Meaning.Safe.Rules.pair_apply _ _ _ (Ch.Meaning.Safe.projectFirst transformSafe)
        weightSafe,
      Ch.Meaning.Safe.Rules.projectFirst_apply _ _ transformSafe]
    rfl
  change lintegral
      (Probability.QuasiBorel.SFinite.bind
        (Probability.QuasiBorel.SFinite.ofProbability
          (meaning (smcp3Sampler forward transform weight) samplerSafe (value, encode x)))
        (Probability.QuasiBorel.SFinite.weightedLane (Types.space next))).val function = _
  rw [stepEq, Probability.QuasiBorel.SFinite.bind_val,
    Measure.lintegral_bind _ _ functionMeas]
  apply lintegral_congr
  intro auxValue
  change lintegral (Probability.QuasiBorel.SFinite.weightedLane (Types.space next) _).val test = _
  rw [Probability.QuasiBorel.SFinite.lintegral_weightedLane test]
  rfl

/-- Law-level SMCP3 premises at an arbitrary QBS encoding with QBS s-finite
reference laws and no first-order carrier restrictions. -/
structure LawPremises {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context))
    {firstGrade secondGrade forwardGrade : Grade} {current next auxiliary reverse : Ty}
    (first : Code context firstGrade current) (second : Code context secondGrade next)
    (forward : Code (current :: context) forwardGrade auxiliary)
    (backward : (context, next) ⊢ Prob reverse)
    (firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current))
    (secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next))
    (forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary))
    (backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)) where
  firstSafe : Ch.Meaning.Safe first Probability.Measure.Set.univ
  secondSafe : Ch.Meaning.Safe second Probability.Measure.Set.univ
  forwardSafe : Ch.Meaning.Safe forward Probability.Measure.Set.univ
  backwardSafe : Ch.Meaning.Safe backward Probability.Measure.Set.univ
  firstDensity : Core.Law.LawAnswer (densityAt encode current firstReference) first
  secondDensity : Core.Law.LawAnswer (densityAt encode next secondReference) second
  forwardDensity : Core.Law.LawAnswer
    (densityAt (Weighted.Law.extendEncoding current encode) auxiliary forwardReference)
    forward
  backwardDensity : Core.Law.LawAnswer
    (densityAt (Weighted.Law.extendEncoding next encode) reverse backwardReference)
    backward

namespace LawPremises

variable {X : Core.Law.QSpace} {context : Ctx}
  {encode : Hom X (Types.environment context)}
  {firstGrade secondGrade forwardGrade : Grade} {current next auxiliary reverse : Ty}
  {first : Code context firstGrade current} {second : Code context secondGrade next}
  {forward : Code (current :: context) forwardGrade auxiliary}
  {backward : (context, next) ⊢ Prob reverse}
  {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
  {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
  {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
    Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
  {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
    Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
  (P : LawPremises encode first second forward backward firstReference secondReference
    forwardReference backwardReference)

/-- `F` carries the source QBS reference laws weighted by `J` to the target
QBS reference laws. -/
abbrev Preserves (_ : LawPremises encode first second forward backward firstReference
      secondReference forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (jacobian : X.Carrier →
      (Types.space current).Carrier × (Types.space auxiliary).Carrier → ENNReal) : Prop :=
  ∀ x function,
    ENNRealMeasurable
      (Probability.QuasiBorel.Space.product (Types.space next) (Types.space reverse)).toMeasurable
      function →
      lintegral (firstReference x).val (fun value =>
          lintegral (forwardReference (value, x)).val (fun auxiliaryValue =>
            ENNReal.mul (jacobian x (value, auxiliaryValue))
              (function (meaning transform transformSafe (auxiliaryValue, value, encode x))))) =
        lintegral (secondReference x).val (fun nextValue =>
          lintegral (backwardReference (nextValue, x)).val
            (fun reverseValue => function (nextValue, reverseValue)))

/-- The weight balances the four scalar densities and `J` at almost every source point. -/
abbrev Balance
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    {weight : (context, current, auxiliary) ⊢ ℝ≥0}
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (jacobian : X.Carrier →
      (Types.space current).Carrier × (Types.space auxiliary).Carrier → ENNReal) : Prop :=
  ∀ x,
    (firstReference x).val.AE fun value =>
      (forwardReference (value, x)).val.AE fun auxiliaryValue =>
        ENNReal.mul (.finite (meaning (smcp3ScalarVal P.firstDensity)
              (smcp3Scalar_safe P.firstDensity) (value, encode x)))
            (ENNReal.mul
              (.finite (meaning (smcp3ScalarVal P.forwardDensity)
                (smcp3Scalar_safe P.forwardDensity) (auxiliaryValue, value, encode x)))
              (.finite (meaning weight weightSafe (auxiliaryValue, value, encode x)))) =
          ENNReal.mul (jacobian x (value, auxiliaryValue))
            (ENNReal.mul
              (.finite (meaning (smcp3ScalarVal P.secondDensity) (smcp3Scalar_safe P.secondDensity)
                ((meaning transform transformSafe (auxiliaryValue, value, encode x)).1,
                  encode x)))
              (.finite (meaning (smcp3ScalarVal P.backwardDensity)
                (smcp3Scalar_safe P.backwardDensity)
                ((meaning transform transformSafe (auxiliaryValue, value, encode x)).2,
                  (meaning transform transformSafe (auxiliaryValue, value, encode x)).1,
                  encode x))))

/-- Where the source and forward densities vanish, so do the target and backward
densities at the transform. -/
abbrev Support
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ) : Prop :=
  ∀ x,
    (firstReference x).val.AE fun value =>
      (forwardReference (value, x)).val.AE fun auxiliaryValue =>
        NNReal.mul (meaning (smcp3ScalarVal P.firstDensity) (smcp3Scalar_safe P.firstDensity)
                (value, encode x))
              (meaning (smcp3ScalarVal P.forwardDensity) (smcp3Scalar_safe P.forwardDensity)
                (auxiliaryValue, value, encode x)) = NNReal.zero →
          NNReal.mul
              (meaning (smcp3ScalarVal P.secondDensity) (smcp3Scalar_safe P.secondDensity)
                ((meaning transform transformSafe (auxiliaryValue, value, encode x)).1,
                  encode x))
              (meaning (smcp3ScalarVal P.backwardDensity) (smcp3Scalar_safe P.backwardDensity)
                ((meaning transform transformSafe (auxiliaryValue, value, encode x)).2,
                  (meaning transform transformSafe (auxiliaryValue, value, encode x)).1,
                  encode x)) = NNReal.zero

end LawPremises

theorem smcp3_density_lintegralAt {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Types.environment context)}
    {firstGrade secondGrade forwardGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) forwardGrade auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    {weight : (context, current, auxiliary) ⊢ ℝ≥0}
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (jacobian : X.Carrier →
      (Types.space current).Carrier × (Types.space auxiliary).Carrier → ENNReal)
    (preserves : P.Preserves transformSafe jacobian)
    (balance : P.Balance transformSafe weightSafe jacobian)
    (x : X.Carrier) (function : (Types.space next).Carrier → ENNReal)
    (functionMeasurable : ENNRealMeasurable (Types.space next).toMeasurable function) :
    lintegral (Monad.Laws.embed firstGrade (Types.space current)
        (meaning first P.firstSafe (encode x))).val (fun value =>
      lintegral (Monad.Laws.embed forwardGrade (Types.space auxiliary)
          (meaning forward P.forwardSafe (value, encode x))).val (fun auxiliaryValue =>
        ENNReal.mul (.finite (meaning weight weightSafe (auxiliaryValue, value, encode x)))
          (function (meaning transform transformSafe (auxiliaryValue, value, encode x)).1))) =
      lintegral (Monad.Laws.embed secondGrade (Types.space next)
        (meaning second P.secondSafe (encode x))).val function := by
  have sourceIsDensity :
      Monad.Laws.embed firstGrade (Types.space current) (meaning first P.firstSafe (encode x)) =
        Probability.QuasiBorel.SFinite.weight (sectionWeight P.firstDensity.witness x)
          (firstReference x) := by
    have eq := target_eq P.firstDensity x
    rw [P.firstDensity.target_of (Core.Law.lawDenotation first P.firstSafe)] at eq
    exact eq
  have targetIsDensity :
      Monad.Laws.embed secondGrade (Types.space next) (meaning second P.secondSafe (encode x)) =
        Probability.QuasiBorel.SFinite.weight (sectionWeight P.secondDensity.witness x)
          (secondReference x) := by
    have eq := target_eq P.secondDensity x
    rw [P.secondDensity.target_of (Core.Law.lawDenotation second P.secondSafe)] at eq
    exact eq
  have forwardIsDensity : ∀ value,
      Monad.Laws.embed forwardGrade (Types.space auxiliary)
          (meaning forward P.forwardSafe (value, encode x)) =
        Probability.QuasiBorel.SFinite.weight
          (sectionWeight P.forwardDensity.witness (value, x))
          (forwardReference (value, x)) := fun value => by
    have eq := target_eq P.forwardDensity (value, x)
    rw [P.forwardDensity.target_of (Core.Law.lawDenotation forward P.forwardSafe)] at eq
    exact eq
  let backwardAt : Hom (Probability.QuasiBorel.Space.product (Types.space next) (Types.space reverse))
      Probability.QuasiBorel.SFinite.weightSpace :=
    Hom.comp P.backwardDensity.witness
      (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.second _ _)
        (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.first _ _)
          (Hom.constant _ _ x)))
  have backwardMass : ∀ nextValue,
      lintegral (backwardReference (nextValue, x)).val (fun v => backwardAt (nextValue, v)) =
        ENNReal.one := fun nextValue => by
    have eq := target_eq P.backwardDensity (nextValue, x)
    rw [P.backwardDensity.target_of (Core.Law.lawDenotation backward P.backwardSafe)] at eq
    have massOne :=
      (Probability.QuasiBorel.SFinite.mass_weight
        (sectionWeight P.backwardDensity.witness (nextValue, x))
        (backwardReference (nextValue, x))).symm.trans
        (congrArg (Probability.QuasiBorel.SFinite.mass (Types.space reverse)) eq.symm)
    exact massOne.trans
      (Probability.QuasiBorel.SFinite.ofProbability_probability
        (meaning backward P.backwardSafe (nextValue, encode x))).univ_eq_one
  let transformAt : Hom
      (Probability.QuasiBorel.Space.product (Types.space current) (Types.space auxiliary))
      (Probability.QuasiBorel.Space.product (Types.space next) (Types.space reverse)) :=
    Hom.comp (meaning transform transformSafe)
      (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.second _ _)
        (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.first _ _)
          (Hom.constant _ _ (encode x))))
  let weightAt : Hom
      (Probability.QuasiBorel.Space.product (Types.space current) (Types.space auxiliary))
      Probability.QuasiBorel.SFinite.weightSpace :=
    Hom.comp Types.finiteWeight
      (Hom.comp (meaning weight weightSafe)
        (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.second _ _)
          (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.first _ _)
            (Hom.constant _ _ (encode x)))))
  let forwardAt : Hom (Types.space current)
      (Probability.QuasiBorel.SFinite.object (Types.space auxiliary)) :=
    MCMC.Invariant.Law.sectionLaw
      (Hom.comp (Monad.Laws.embed forwardGrade (Types.space auxiliary))
        (meaning forward P.forwardSafe))
      (encode x)
  have backEq : ∀ y v, backwardAt (y, v) = sectionWeight P.backwardDensity.witness (y, x) v :=
    fun _ _ => rfl
  exact smcp3_qbs_lintegral
    (forward := forwardAt)
    (forwardDensity := fun value => sectionWeight P.forwardDensity.witness (value, x))
    (jacobian := jacobian x)
    sourceIsDensity forwardIsDensity targetIsDensity backwardMass
    (transform := transformAt) (weight := weightAt)
    (Measure.AE.mono (balance x) fun value balanced =>
      Measure.AE.mono balanced fun auxiliaryValue balancedAt => by
        change ENNReal.mul (sectionWeight P.firstDensity.witness x value)
            (ENNReal.mul (sectionWeight P.forwardDensity.witness (value, x) auxiliaryValue) _) = _
        rw [backEq, ← smcp3Scalar_realizes P.firstDensity x value,
          ← smcp3Scalar_realizes P.forwardDensity (value, x) auxiliaryValue,
          ← smcp3Scalar_realizes P.secondDensity x _,
          ← smcp3Scalar_realizes P.backwardDensity _ _]
        exact balancedAt)
    (preserves x) (function := Probability.QuasiBorel.SFinite.measurableTest functionMeasurable)

theorem smcp3_lawAt {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Types.environment context)}
    {firstGrade secondGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) .prob auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    {weight : (context, current, auxiliary) ⊢ ℝ≥0}
    (weightSafe : Ch.Meaning.Safe weight Probability.Measure.Set.univ)
    (jacobian : X.Carrier →
      (Types.space current).Carrier × (Types.space auxiliary).Carrier → ENNReal)
    (preserves : P.Preserves transformSafe jacobian)
    (balance : P.Balance transformSafe weightSafe jacobian) :
    ∃ samplerSafe : Ch.Meaning.Safe (smcp3Sampler forward transform weight)
        Probability.Measure.Set.univ,
      ∀ x,
        Probability.QuasiBorel.SFinite.bind
            (Monad.Laws.embed firstGrade (Types.space current)
              (meaning first P.firstSafe (encode x)))
            (Probability.QuasiBorel.SFinite.stepBarycenter
              (Weighted.ComposeQBS.weightedSteps samplerSafe (encode x))) =
          Monad.Laws.embed secondGrade (Types.space next)
            (meaning second P.secondSafe (encode x)) :=
  smcp3_stepBarycenter_of_lintegral P.firstSafe P.secondSafe P.forwardSafe transformSafe weightSafe
    (fun x function functionMeas =>
      smcp3_density_lintegralAt P transformSafe weightSafe jacobian preserves balance x function
        functionMeas)

/-- Law-level `smcp3MoveAt`: move every lane by `forward` and `transform`,
multiplying weights by the density ratio, without first-order carrier
restrictions. -/
@[macro_inline] def smcp3MoveAt {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context)) {count : Nat} [NeZero count]
    {firstGrade secondGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) .prob auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    (preserves : P.Preserves transformSafe (fun _ _ => ENNReal.one))
    (support : P.Support transformSafe) :
    SMC.Population.Target.MoveAnswer encode count count first second :=
  let weight := smcp3WeightVal (smcp3ScalarVal P.firstDensity) (smcp3ScalarVal P.secondDensity)
    (smcp3ScalarVal P.forwardDensity) (smcp3ScalarVal P.backwardDensity) transform
  let weightSafe := smcp3WeightVal_safe (smcp3Scalar_safe P.firstDensity)
    (smcp3Scalar_safe P.secondDensity) (smcp3Scalar_safe P.forwardDensity)
    (smcp3Scalar_safe P.backwardDensity) transformSafe
  SMC.Templates.propagateAt encode count (smcp3Sampler forward transform weight)
    P.firstSafe P.secondSafe
    (smcp3_lawAt P transformSafe weightSafe (fun _ _ => ENNReal.one) preserves
      (fun x =>
        Measure.AE.mono (support x) fun value supported =>
          Measure.AE.mono supported fun auxiliaryValue supportedAt =>
            (smcp3WeightVal_balance (smcp3Scalar_safe P.firstDensity)
                (smcp3Scalar_safe P.secondDensity) (smcp3Scalar_safe P.forwardDensity)
                (smcp3Scalar_safe P.backwardDensity) transformSafe
                (auxiliaryValue, value, encode x) supportedAt).trans
              (ENNReal.one_mul _).symm))

/-- Law-level `smcp3JacobianMoveAt`: SMCP3 with a Jacobian at an arbitrary QBS
encoding without first-order carrier restrictions. -/
@[macro_inline] def smcp3JacobianMoveAt {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context)) {count : Nat} [NeZero count]
    {firstGrade secondGrade : Grade} {current next auxiliary reverse : Ty}
    {first : Code context firstGrade current} {second : Code context secondGrade next}
    {forward : Code (current :: context) .prob auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space current)}
    {secondReference : X.Carrier → Probability.QuasiBorel.SFinite.Law (Types.space next)}
    {forwardReference : (Probability.QuasiBorel.Space.product (Types.space current) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space auxiliary)}
    {backwardReference : (Probability.QuasiBorel.Space.product (Types.space next) X).Carrier →
      Probability.QuasiBorel.SFinite.Law (Types.space reverse)}
    (P : LawPremises encode first second forward backward firstReference secondReference
      forwardReference backwardReference)
    {transform : (context, current, auxiliary) ⊢ next × reverse}
    (transformSafe : Ch.Meaning.Safe transform Probability.Measure.Set.univ)
    {jacobian : (context, current, auxiliary) ⊢ ℝ≥0}
    (jacobianSafe : Ch.Meaning.Safe jacobian Probability.Measure.Set.univ)
    (preserves : P.Preserves transformSafe fun x pair =>
      .finite (meaning jacobian jacobianSafe (pair.2, pair.1, encode x)))
    (support : P.Support transformSafe) :
    SMC.Population.Target.MoveAnswer encode count count first second :=
  let weight := smcp3JacobianWeightVal (smcp3ScalarVal P.firstDensity)
    (smcp3ScalarVal P.secondDensity) (smcp3ScalarVal P.forwardDensity)
    (smcp3ScalarVal P.backwardDensity) transform jacobian
  let weightSafe := smcp3JacobianWeightVal_safe (smcp3Scalar_safe P.firstDensity)
    (smcp3Scalar_safe P.secondDensity) (smcp3Scalar_safe P.forwardDensity)
    (smcp3Scalar_safe P.backwardDensity) transformSafe jacobianSafe
  SMC.Templates.propagateAt encode count (smcp3Sampler forward transform weight)
    P.firstSafe P.secondSafe
    (smcp3_lawAt P transformSafe weightSafe
      (fun x pair => .finite (meaning jacobian jacobianSafe (pair.2, pair.1, encode x)))
      preserves (fun x =>
        Measure.AE.mono (support x) fun value supported =>
          Measure.AE.mono supported fun auxiliaryValue supportedAt =>
            smcp3JacobianWeightVal_balance (smcp3Scalar_safe P.firstDensity)
              (smcp3Scalar_safe P.secondDensity) (smcp3Scalar_safe P.forwardDensity)
              (smcp3Scalar_safe P.backwardDensity) transformSafe jacobianSafe
              (auxiliaryValue, value, encode x)
              fun zero => by rw [supportedAt zero]; exact NNReal.mul_zero _))

end LawMove

section Move

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {current next auxiliary reverse : Ty} {currentType : FirstOrder current}
  {nextType : FirstOrder next} {auxiliaryType : FirstOrder auxiliary}
  {reverseType : FirstOrder reverse} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode} {count : Nat} [NeZero count]
  {encoding : Encoding source environment} {forwardGrade : Grade}
  {first : context ⊢ Measure current} {second : context ⊢ Measure next}
  {backward : (context, next) ⊢ Prob reverse} {firstReference : Kernel source currentType.space}
  {secondReference : Kernel source nextType.space}
  {forwardReference : Kernel (Space.product source currentType.space) auxiliaryType.space}
  {backwardReference : Kernel (Space.product source nextType.space) reverseType.space}

/-- What every SMCP3 move is given about its programs: the meanings of the
targets `π` and `π'` and of the programs `K` and `L`, and their densities
against the caller's references. The transform `F` is the move's own choice
and is passed beside it. -/
structure Premises (measurable : MeasurableMap source environment.space encode)
    (first : context ⊢ Measure current) (second : context ⊢ Measure next)
    (forward : Code (current :: context) forwardGrade auxiliary)
    (backward : (context, next) ⊢ Prob reverse) (firstReference : Kernel source currentType.space)
    (secondReference : Kernel source nextType.space)
    (forwardReference : Kernel (Space.product source currentType.space) auxiliaryType.space)
    (backwardReference : Kernel (Space.product source nextType.space) reverseType.space) where
  firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType first
  secondMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment nextType second
  forwardMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
    (FirstOrderContext.cons currentType environment) auxiliaryType forward
  backwardMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
    (FirstOrderContext.cons nextType environment) reverseType backward
  firstDensity : Exact.Plan.ChurchDensityAnswer source environment currentType encode measurable .sfin
    first firstReference
  secondDensity : Exact.Plan.ChurchDensityAnswer source environment nextType encode measurable .sfin
    second secondReference
  forwardDensity : Exact.Plan.ChurchDensityAnswer (Space.product source currentType.space)
    (FirstOrderContext.cons currentType environment) auxiliaryType (Templates.extendEncode encode)
    (Templates.extendEncode_measurable currentType measurable) forwardGrade forward
    forwardReference
  backwardDensity : Exact.Plan.ChurchDensityAnswer (Space.product source nextType.space)
    (FirstOrderContext.cons nextType environment) reverseType (Templates.extendEncode encode)
    (Templates.extendEncode_measurable nextType measurable) .prob backward backwardReference

namespace Premises

variable {forward : Code (current :: context) forwardGrade auxiliary}
  (P : Premises measurable first second forward backward firstReference secondReference
    forwardReference backwardReference)

/-- `F` carries the source references weighted by `J` to the target references.
It reads only the references of the premises, so a proof may rewrite them. -/
abbrev Preserves (_ : Premises measurable first second forward backward firstReference
      secondReference forwardReference backwardReference)
    (transform : ChurchValue
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (.product nextType reverseType))
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal) : Prop :=
  ∀ parameter function,
    ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
      lintegral (firstReference parameter) (fun value =>
          lintegral (forwardReference (parameter, value)) (fun auxiliaryValue =>
            ENNReal.mul (jacobian parameter (value, auxiliaryValue))
              (function (transform.eval (auxiliaryValue, value, encode parameter))))) =
        lintegral (secondReference parameter) (fun nextValue =>
          lintegral (backwardReference (parameter, nextValue))
            (fun reverseValue => function (nextValue, reverseValue)))

/-- The weight balances the four densities and `J` at almost every source point. -/
abbrev Balance (transform : ChurchValue
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (.product nextType reverseType))
    (weight : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal) : Prop :=
  ∀ parameter,
    (firstReference parameter).AE fun value =>
      (forwardReference (parameter, value)).AE fun auxiliaryValue =>
        ENNReal.mul (.finite (P.firstDensity.exhibit.eval (value, encode parameter)))
            (ENNReal.mul
              (.finite (P.forwardDensity.exhibit.eval (auxiliaryValue, value, encode parameter)))
              (.finite (weight.eval (auxiliaryValue, value, encode parameter)))) =
          ENNReal.mul (jacobian parameter (value, auxiliaryValue))
            (ENNReal.mul
              (.finite (P.secondDensity.exhibit.eval
                ((transform.eval (auxiliaryValue, value, encode parameter)).1, encode parameter)))
              (.finite (P.backwardDensity.exhibit.eval
                ((transform.eval (auxiliaryValue, value, encode parameter)).2,
                  (transform.eval (auxiliaryValue, value, encode parameter)).1,
                  encode parameter))))

/-- Where the source and forward densities vanish, so do the target and backward
densities at the transform. -/
abbrev Support (transform : ChurchValue
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (.product nextType reverseType)) : Prop :=
  ∀ parameter,
    (firstReference parameter).AE fun value =>
      (forwardReference (parameter, value)).AE fun auxiliaryValue =>
        NNReal.mul (P.firstDensity.exhibit.eval (value, encode parameter))
              (P.forwardDensity.exhibit.eval (auxiliaryValue, value, encode parameter)) =
            NNReal.zero →
          NNReal.mul
              (P.secondDensity.exhibit.eval
                ((transform.eval (auxiliaryValue, value, encode parameter)).1, encode parameter))
              (P.backwardDensity.exhibit.eval
                ((transform.eval (auxiliaryValue, value, encode parameter)).2,
                  (transform.eval (auxiliaryValue, value, encode parameter)).1,
                  encode parameter)) = NNReal.zero

end Premises

/-- The law every SMCP3 move proves. A weight that balances the four densities
and a Jacobian `J` at almost every source point, with `F` carrying the source
references weighted by `J` to the target references, makes the lane sampler
carry the current target to the next. `J` is a plain function of the
parameter, the lane's value and the auxiliary: it enters only through the
balance and `preserves`, so the sampler never computes it unless the weight
does. -/
theorem smcp3_density_lintegral {forward : Code (current :: context) forwardGrade auxiliary}
    (P : Premises measurable first second forward backward firstReference secondReference
      forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (weight : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal)
    (preserves : P.Preserves transform jacobian)
    (balance : P.Balance transform weight jacobian)
    (parameter : α) (function : next.denote base → ENNReal)
    (functionMeasurable : ENNRealMeasurable nextType.space function) :
    lintegral (P.firstMeaning.kernel (encode parameter)) (fun value =>
        lintegral (sectionAt P.forwardMeaning.kernel (encode parameter) value)
          (fun auxiliaryValue =>
            ENNReal.mul (.finite (weight.eval (auxiliaryValue, value, encode parameter)))
              (function (transform.eval (auxiliaryValue, value, encode parameter)).1))) =
      lintegral (P.secondMeaning.kernel (encode parameter)) function := by
  obtain ⟨firstWitness, ⟨firstMeasurable, firstIsDensity⟩, firstRealizes⟩ :=
    law_holds_target P.firstDensity
  rw [law_target_reading P.firstDensity P.firstMeaning] at firstIsDensity
  obtain ⟨secondWitness, ⟨secondMeasurable, secondIsDensity⟩, secondRealizes⟩ :=
    law_holds_target P.secondDensity
  rw [law_target_reading P.secondDensity P.secondMeaning] at secondIsDensity
  obtain ⟨forwardWitness, ⟨forwardMeasurable, forwardIsDensity⟩, forwardRealizes⟩ :=
    law_holds_target P.forwardDensity
  rw [law_target_reading P.forwardDensity P.forwardMeaning] at forwardIsDensity
  obtain ⟨backwardWitness, ⟨backwardMeasurable, backwardIsDensity⟩, backwardRealizes⟩ :=
    law_holds_target P.backwardDensity
  rw [law_target_reading P.backwardDensity P.backwardMeaning] at backwardIsDensity
  have sourceIsDensity := firstIsDensity parameter
  have targetIsDensity := secondIsDensity parameter
  rw [Kernel.precomp_apply] at sourceIsDensity targetIsDensity
  have backwardMass : ∀ nextValue,
      lintegral (backwardReference (parameter, nextValue))
          (backwardWitness (parameter, nextValue)) = ENNReal.one := by
    intro nextValue
    have probability :=
      P.backwardMeaning.kernel_isProbability (Templates.extendEncode encode (parameter, nextValue))
    have density := backwardIsDensity (parameter, nextValue)
    rw [Kernel.precomp_apply] at density
    have sectionMeasurable : ENNRealMeasurable reverseType.space
        (backwardWitness (parameter, nextValue)) :=
      backwardMeasurable.comp (Space.pair_measurable
        (MeasurableMap.constant _ _ (parameter, nextValue)) (MeasurableMap.identity _))
    calc
      lintegral (backwardReference (parameter, nextValue))
          (backwardWitness (parameter, nextValue)) =
        lintegral (backwardReference (parameter, nextValue)) (fun reverseValue =>
          ENNReal.mul (backwardWitness (parameter, nextValue) reverseValue) ENNReal.one) :=
        lintegral_congr _ fun _ => (ENNReal.mul_one _).symm
      _ = lintegral
          ((backwardReference (parameter, nextValue)).withDensity
            (backwardWitness (parameter, nextValue)))
          (fun _ => ENNReal.one) :=
        (lintegral_withDensity _ sectionMeasurable (ENNRealMeasurable.constant _ _)).symm
      _ = ENNReal.one := by
        rw [lintegral_const, ENNReal.one_mul, ← density]
        exact probability.univ_eq_one
  exact smcp3_lintegral (source := P.firstMeaning.kernel (encode parameter))
    (forward := sectionAt P.forwardMeaning.kernel (encode parameter))
    (refU := fun value => forwardReference (parameter, value))
    (forwardDensity := fun value => forwardWitness (parameter, value))
    (refV := fun nextValue => backwardReference (parameter, nextValue))
    (backwardDensity := fun nextValue => backwardWitness (parameter, nextValue))
    (weight := fun pair => ENNReal.finite (weight.eval (pair.2, pair.1, encode parameter)))
    (jacobian := jacobian parameter)
    (firstMeasurable.comp
      (Space.pair_measurable (MeasurableMap.constant _ _ parameter) (MeasurableMap.identity _)))
    sourceIsDensity (sectionAtFinite P.forwardMeaning.kernel_isSFinite (encode parameter))
    (fun value =>
      forwardMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ (parameter, value))
        (MeasurableMap.identity _)))
    (fun value => by
      rw [Templates.sectionAt_extend currentType measurable]
      exact forwardIsDensity (parameter, value))
    (secondMeasurable.comp
      (Space.pair_measurable (MeasurableMap.constant _ _ parameter) (MeasurableMap.identity _)))
    targetIsDensity
    (backwardMeasurable.comp (Space.pair_measurable
      (Space.pair_measurable (MeasurableMap.constant _ _ parameter) (Space.first_measurable _ _))
      (Space.second_measurable _ _)))
    backwardMass
    (transformAt_measurable environment currentType nextType auxiliaryType reverseType transform
      (encode parameter))
    ((ValueMeasurable.weight weight.evidence.measurable).comp (Space.pair_measurable
      (Space.second_measurable _ _)
      (Space.pair_measurable (Space.first_measurable _ _)
        (MeasurableMap.constant _ environment.space (encode parameter)))))
    (Measure.AE.mono (balance parameter) fun value balanced =>
      Measure.AE.mono balanced fun auxiliaryValue balancedAt => by
        dsimp only
        rw [← firstRealizes parameter value, ← forwardRealizes (parameter, value) auxiliaryValue,
          ← secondRealizes parameter, ← backwardRealizes (parameter, _)]
        exact balancedAt)
    (fun function functionMeasurable => preserves parameter function functionMeasurable)
    functionMeasurable

theorem smcp3_density_lintegral_qbs {forward : (context, current) ⊢ Prob auxiliary}
    (P : Premises encoding.measurable first second forward backward firstReference secondReference
      forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (weight : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal)
    (preserves : P.Preserves transform jacobian)
    (balance : P.Balance transform weight jacobian)
    (x : (Probability.QuasiBorel.Space.ofMeasurable Probability.Measure.Real.borel source).Carrier)
    (function : (Types.space next).Carrier → ENNReal)
    (functionMeasurable : ENNRealMeasurable (Types.space next).toMeasurable function) :
    lintegral (Monad.Laws.embed .sfin (Types.space current)
        (Ch.Meaning.Safe.Meaning.meaning first P.firstMeaning.safe
          (lawEncoding encoding.measurable x))).val (fun value =>
      lintegral (Monad.Laws.embed .prob (Types.space auxiliary)
          (Ch.Meaning.Safe.Meaning.meaning forward P.forwardMeaning.safe
            (value, lawEncoding encoding.measurable x))).val (fun auxiliaryValue =>
        ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning weight.value
            (Ch.Meaning.Safe.of_pure weight.evidence.pure (region := _))
            (auxiliaryValue, value, lawEncoding encoding.measurable x)))
          (function (Ch.Meaning.Safe.Meaning.meaning transform.value
            (Ch.Meaning.Safe.of_pure transform.evidence.pure (region := _))
            (auxiliaryValue, value, lawEncoding encoding.measurable x)).1))) =
      lintegral (Monad.Laws.embed .sfin (Types.space next)
        (Ch.Meaning.Safe.Meaning.meaning second P.secondMeaning.safe
          (lawEncoding encoding.measurable x))).val function := by
  let atomFn : next.denote base → ENNReal := fun atom =>
    function (Ch.Meaning.Space.Comparison.ofAtomic nextType atom)
  have atomFnMeas : ENNRealMeasurable nextType.space atomFn :=
    functionMeasurable.comp (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable nextType)
  have held := smcp3_density_lintegral P transform weight jacobian preserves balance x atomFn
    atomFnMeas
  have rhs :
      lintegral (P.secondMeaning.kernel (encoding.encode x)) atomFn =
        lintegral (Monad.Laws.embed .sfin (Types.space next)
          (Ch.Meaning.Safe.Meaning.meaning second P.secondMeaning.safe
            (lawEncoding encoding.measurable x))).val function := by
    rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq .sfin,
      Probability.Measure.lintegral_map _ _ (Ch.Meaning.FirstOrder.Values.toAtomic_measurable nextType)
        atomFnMeas]
    exact lintegral_congr _ fun point =>
      congrArg function (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic nextType point)
  have weightSafe : Ch.Meaning.Safe weight.value Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.of_pure weight.evidence.pure (region := _)
  have transformSafe : Ch.Meaning.Safe transform.value Probability.Measure.Set.univ :=
    Ch.Meaning.Safe.of_pure transform.evidence.pure (region := _)
  have envMeas : ENNRealMeasurable (Types.space current).toMeasurable (fun value =>
      lintegral (Monad.Laws.embed .prob (Types.space auxiliary)
          (Ch.Meaning.Safe.Meaning.meaning forward P.forwardMeaning.safe
            (value, lawEncoding encoding.measurable x))).val (fun auxiliaryValue =>
        ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe
            (auxiliaryValue, value, lawEncoding encoding.measurable x)))
          (function (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe
            (auxiliaryValue, value, lawEncoding encoding.measurable x)).1))) := by
    let integrand : Probability.QuasiBorel.Hom
        (Probability.QuasiBorel.Space.product (Types.space current) (Types.space auxiliary))
        Probability.QuasiBorel.SFinite.weightSpace :=
      Probability.QuasiBorel.Hom.comp Probability.QuasiBorel.SFinite.weightMul
        (Probability.QuasiBorel.Space.pair
          (Probability.QuasiBorel.Hom.comp Types.finiteWeight
            (Probability.QuasiBorel.Hom.comp
              (Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe)
              (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.second _ _)
                (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.first _ _)
                  (Probability.QuasiBorel.Hom.constant _ _ (lawEncoding encoding.measurable x))))))
          (Probability.QuasiBorel.Hom.comp
            (Probability.QuasiBorel.SFinite.measurableTest functionMeasurable)
            (Probability.QuasiBorel.Hom.comp (Probability.QuasiBorel.Space.first _ _)
              (Probability.QuasiBorel.Hom.comp
                (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe)
                (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.second _ _)
                  (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.first _ _)
                    (Probability.QuasiBorel.Hom.constant _ _
                      (lawEncoding encoding.measurable x))))))))
    let fwdHom : Probability.QuasiBorel.Hom (Types.space current)
        (Probability.QuasiBorel.SFinite.object (Types.space auxiliary)) :=
      MCMC.Invariant.Law.sectionLaw
        (Probability.QuasiBorel.Hom.comp (Monad.Laws.embed .prob (Types.space auxiliary))
          (Ch.Meaning.Safe.Meaning.meaning forward P.forwardMeaning.safe))
        (lawEncoding encoding.measurable x)
    have eqInt : (fun value =>
        lintegral (Monad.Laws.embed .prob (Types.space auxiliary)
            (Ch.Meaning.Safe.Meaning.meaning forward P.forwardMeaning.safe
              (value, lawEncoding encoding.measurable x))).val (fun auxiliaryValue =>
          ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe
              (auxiliaryValue, value, lawEncoding encoding.measurable x)))
            (function (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe
              (auxiliaryValue, value, lawEncoding encoding.measurable x)).1))) =
        Probability.QuasiBorel.Hom.comp
          (Probability.QuasiBorel.SFinite.integral (Types.space auxiliary))
          (Probability.QuasiBorel.Space.pair (Probability.QuasiBorel.Space.curry integrand) fwdHom) := by
      funext value
      change _ = Probability.QuasiBorel.SFinite.integral (Types.space auxiliary)
        (Probability.QuasiBorel.Space.curry integrand value, fwdHom value)
      rw [Probability.QuasiBorel.SFinite.integral_apply]
      rfl
    rw [eqInt]
    exact Probability.QuasiBorel.SFinite.weight_measurable _
  have atomOuterMeas : ENNRealMeasurable currentType.space (fun valueAtom =>
      lintegral (sectionAt P.forwardMeaning.kernel (encoding.encode x) valueAtom)
        (fun auxiliaryValue =>
          ENNReal.mul (.finite (weight.eval (auxiliaryValue, valueAtom, encoding.encode x)))
            (atomFn (transform.eval (auxiliaryValue, valueAtom, encoding.encode x)).1))) := by
    have stepEq : (fun valueAtom =>
        lintegral (sectionAt P.forwardMeaning.kernel (encoding.encode x) valueAtom)
          (fun auxiliaryValue =>
            ENNReal.mul (.finite (weight.eval (auxiliaryValue, valueAtom, encoding.encode x)))
              (atomFn (transform.eval (auxiliaryValue, valueAtom, encoding.encode x)).1))) =
        fun valueAtom =>
          lintegral (Monad.Laws.embed .prob (Types.space auxiliary)
              (Ch.Meaning.Safe.Meaning.meaning forward P.forwardMeaning.safe
                (Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
                  lawEncoding encoding.measurable x))).val (fun auxiliaryValue =>
            ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe
                (auxiliaryValue, Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
                  lawEncoding encoding.measurable x)))
              (function (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe
                (auxiliaryValue, Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
                  lawEncoding encoding.measurable x)).1)) := by
      funext valueAtom
      rw [sectionAt_apply,
        Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        Ch.Meaning.FirstOrder.Values.lawMeasure_eq .prob]
      have innerMeas : ENNRealMeasurable auxiliaryType.space (fun auxiliaryAtom =>
          ENNReal.mul (.finite (weight.eval (auxiliaryAtom, valueAtom, encoding.encode x)))
            (atomFn (transform.eval (auxiliaryAtom, valueAtom, encoding.encode x)).1)) :=
        ENNRealMeasurable.mul
          (ENNRealMeasurable.comp
            (target := (FirstOrderContext.cons auxiliaryType
              (FirstOrderContext.cons currentType environment)).space)
            (before := fun auxiliaryAtom => (auxiliaryAtom, valueAtom, encoding.encode x))
            (ValueMeasurable.weight weight.evidence.measurable)
            (Space.pair_measurable (MeasurableMap.identity auxiliaryType.space)
              (MeasurableMap.constant auxiliaryType.space
                (FirstOrderContext.cons currentType environment).space
                (valueAtom, encoding.encode x))))
          (atomFnMeas.comp (MeasurableMap.comp
            (Space.first_measurable nextType.space reverseType.space)
            (MeasurableMap.comp
              (transformAt_measurable environment currentType nextType auxiliaryType reverseType
                transform (encoding.encode x))
              (Space.pair_measurable
                (MeasurableMap.constant auxiliaryType.space currentType.space valueAtom)
                (MeasurableMap.identity auxiliaryType.space)))))
      rw [Probability.Measure.lintegral_map _ _
        (Ch.Meaning.FirstOrder.Values.toAtomic_measurable auxiliaryType) innerMeas]
      apply lintegral_congr
      intro auxPoint
      have wEq : weight.eval
            (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint, valueAtom,
              encoding.encode x) =
          Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe
            (auxPoint, Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
              lawEncoding encoding.measurable x) := by
        have carried := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
          (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
          (.real .nonneg) weight.value weight.evidence.pure weightSafe
          (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint, valueAtom,
            encoding.encode x)
        have auxEq : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
            (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
            (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint, valueAtom,
              encoding.encode x) =
            (auxPoint, Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
              lawEncoding encoding.measurable x) :=
          Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic auxiliaryType auxPoint)
            (Prod.ext rfl rfl)
        rw [auxEq] at carried
        exact carried.symm
      have tEq : (transform.eval
            (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint, valueAtom,
              encoding.encode x)).1 =
          Ch.Meaning.Space.Comparison.toAtomic nextType
            (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe
              (auxPoint, Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
                lawEncoding encoding.measurable x)).1 := by
        have carried := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
          (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
          (.product nextType reverseType) transform.value transform.evidence.pure transformSafe
          (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint, valueAtom,
            encoding.encode x)
        have auxEq : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
            (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
            (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint, valueAtom,
              encoding.encode x) =
            (auxPoint, Ch.Meaning.Space.Comparison.ofAtomic currentType valueAtom,
              lawEncoding encoding.measurable x) :=
          Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic auxiliaryType auxPoint)
            (Prod.ext rfl rfl)
        rw [auxEq] at carried
        exact (congrArg Prod.fst carried).symm
      rw [wEq, tEq]
      simp only [atomFn, Ch.Meaning.Space.Comparison.ofAtomic_toAtomic]
    rw [stepEq]
    exact envMeas.comp (Ch.Meaning.FirstOrder.Values.ofAtomic_measurable currentType)
  have lhs :
      lintegral (P.firstMeaning.kernel (encoding.encode x)) (fun valueAtom =>
          lintegral (sectionAt P.forwardMeaning.kernel (encoding.encode x) valueAtom)
            (fun auxiliaryValue =>
              ENNReal.mul (.finite (weight.eval (auxiliaryValue, valueAtom, encoding.encode x)))
                (atomFn (transform.eval (auxiliaryValue, valueAtom, encoding.encode x)).1))) =
        lintegral (Monad.Laws.embed .sfin (Types.space current)
            (Ch.Meaning.Safe.Meaning.meaning first P.firstMeaning.safe
              (lawEncoding encoding.measurable x))).val (fun value =>
          lintegral (Monad.Laws.embed .prob (Types.space auxiliary)
              (Ch.Meaning.Safe.Meaning.meaning forward P.forwardMeaning.safe
                (value, lawEncoding encoding.measurable x))).val (fun auxiliaryValue =>
            ENNReal.mul (.finite (Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe
                (auxiliaryValue, value, lawEncoding encoding.measurable x)))
              (function (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe
                (auxiliaryValue, value, lawEncoding encoding.measurable x)).1))) := by
    rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq .sfin,
      Probability.Measure.lintegral_map _ _
        (Ch.Meaning.FirstOrder.Values.toAtomic_measurable currentType) atomOuterMeas]
    apply lintegral_congr
    intro value
    rw [sectionAt_apply,
      Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      Ch.Meaning.FirstOrder.Values.lawMeasure_eq .prob]
    have innerMeas : ENNRealMeasurable auxiliaryType.space (fun auxiliaryAtom =>
        ENNReal.mul (.finite (weight.eval (auxiliaryAtom,
            Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x)))
          (atomFn (transform.eval (auxiliaryAtom,
            Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x)).1)) :=
      ENNRealMeasurable.mul
        (ENNRealMeasurable.comp
          (target := (FirstOrderContext.cons auxiliaryType
            (FirstOrderContext.cons currentType environment)).space)
          (before := fun auxiliaryAtom =>
            (auxiliaryAtom, Ch.Meaning.Space.Comparison.toAtomic currentType value,
              encoding.encode x))
          (ValueMeasurable.weight weight.evidence.measurable)
          (Space.pair_measurable (MeasurableMap.identity auxiliaryType.space)
            (MeasurableMap.constant auxiliaryType.space
              (FirstOrderContext.cons currentType environment).space
              (Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x))))
        (atomFnMeas.comp (MeasurableMap.comp
          (Space.first_measurable nextType.space reverseType.space)
          (MeasurableMap.comp
            (transformAt_measurable environment currentType nextType auxiliaryType reverseType
              transform (encoding.encode x))
            (Space.pair_measurable
              (MeasurableMap.constant auxiliaryType.space currentType.space
                (Ch.Meaning.Space.Comparison.toAtomic currentType value))
              (MeasurableMap.identity auxiliaryType.space)))))
    have pointEq : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
          (FirstOrderContext.cons currentType environment)
          (Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x) =
        (value, lawEncoding encoding.measurable x) :=
      Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic currentType value) rfl
    rw [pointEq,
      Probability.Measure.lintegral_map _ _
        (Ch.Meaning.FirstOrder.Values.toAtomic_measurable auxiliaryType) innerMeas]
    apply lintegral_congr
    intro auxPoint
    have auxEq : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint,
          Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x) =
        (auxPoint, value, lawEncoding encoding.measurable x) :=
      Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic auxiliaryType auxPoint)
        (Prod.ext (Ch.Meaning.Space.Comparison.ofAtomic_toAtomic currentType value) rfl)
    have wEq := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) weight.value weight.evidence.pure weightSafe
      (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint,
        Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x)
    have tEq := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType) transform.value transform.evidence.pure transformSafe
      (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint,
        Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x)
    rw [auxEq] at wEq tEq
    have wEq' : weight.eval (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint,
        Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x) =
        Ch.Meaning.Safe.Meaning.meaning weight.value weightSafe
          (auxPoint, value, lawEncoding encoding.measurable x) := wEq.symm
    have tEq' : (transform.eval (Ch.Meaning.Space.Comparison.toAtomic auxiliaryType auxPoint,
        Ch.Meaning.Space.Comparison.toAtomic currentType value, encoding.encode x)).1 =
        Ch.Meaning.Space.Comparison.toAtomic nextType
          (Ch.Meaning.Safe.Meaning.meaning transform.value transformSafe
            (auxPoint, value, lawEncoding encoding.measurable x)).1 :=
      (congrArg Prod.fst tEq).symm
    rw [wEq', tEq']
    simp only [atomFn, Ch.Meaning.Space.Comparison.ofAtomic_toAtomic]
  exact lhs.symm.trans (held.trans rhs)

theorem smcp3_law {forward : (context, current) ⊢ Prob auxiliary}
    (P : Premises measurable first second forward backward firstReference secondReference
      forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (weight : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal)
    (preserves : P.Preserves transform jacobian)
    (balance : P.Balance transform weight jacobian) :
    ∃ samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons currentType environment) (.product nextType (.real .nonneg))
        (smcp3Sampler forward transform.value weight.value),
      ∀ parameter,
        ((law_meaning P.firstDensity).kernel (encode parameter)).bind
            (barycenterKernel (sectionAt (samplerMeaning.kernel) (encode parameter))) =
          (law_meaning P.secondDensity).kernel (encode parameter) := by
  have firstKernel : (law_meaning P.firstDensity).kernel = P.firstMeaning.kernel := rfl
  have secondKernel : (law_meaning P.secondDensity).kernel = P.secondMeaning.kernel := rfl
  rw [firstKernel, secondKernel]
  suffices facts : Weighted.Estimators.Step.LaneSMCStepFacts environment currentType auxiliaryType nextType encode
      (fun parameter => P.firstMeaning.kernel (encode parameter))
      (fun parameter => P.secondMeaning.kernel (encode parameter))
      (.bind forward (.ret Code.unitDraw)) (.ret weight.value) (.fst transform.value) from
    Weighted.Estimators.Step.smcStepCode_law
      (smcp3_lawRefines forward transform.value weight.value).kernelRefines facts
  have forwardReading := P.forwardMeaning
  have stepReading := Weighted.Estimators.Estimate.unitStepFirstOrder forwardReading
  refine ⟨stepReading, Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret weight.evidence.pure, _,
    ValueMeasurable.fst (leftType := nextType) (rightType := reverseType)
      transform.evidence.measurable,
    fun parameter value auxiliaryValue =>
      ENNReal.finite (weight.eval (auxiliaryValue, value, encode parameter)),
    fun parameter value =>
      Weighted.Estimators.Step.value_unbiased_reading (FirstOrderContext.cons currentType environment)
        auxiliaryType weight (value, encode parameter),
    fun parameter function functionMeasurable => ?_⟩
  refine (lintegral_congr _ fun value =>
      congrArg (fun measure => lintegral measure _)
        (Weighted.Estimators.Step.unitStep_reading_barycenter forwardReading
          (value, encode parameter))).trans
    ?_
  simpa only [phrase_eval, sectionAt_apply, ChurchValue.eval] using
    smcp3_density_lintegral P transform weight jacobian preserves balance parameter function
      functionMeasurable

/-- `smcp3`: move every lane by the forward kernel and the transform, and
multiply its weight by the ratio of the next target and backward densities to
the current target and forward densities. The four densities are answers about
the programs `π`, `π'`, `K` and `L`; the references they are stated against are
the caller's choice, and `preserves` ties them together through the transform.
`L` enters only through its density, so the move never runs it. -/
@[macro_inline] def smcp3Move {forward : (context, current) ⊢ Prob auxiliary}
    (P : Premises encoding.measurable first second forward backward firstReference
      secondReference forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
        lintegral (firstReference parameter) (fun value =>
            lintegral (forwardReference (parameter, value)) (fun auxiliaryValue =>
              function (transform.eval (auxiliaryValue, value, encoding.encode parameter)))) =
          lintegral (secondReference parameter) (fun nextValue =>
            lintegral (backwardReference (parameter, nextValue))
              (fun reverseValue => function (nextValue, reverseValue))))
    (support : P.Support transform) :
    Templates.Encoded.MoveAnswer source environment count first second
      encoding :=
  let weight := smcp3Weight environment currentType nextType auxiliaryType reverseType
    P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
    P.backwardDensity.exhibit transform
  SMC.Templates.propagate (smcp3Sampler forward transform.value weight.value)
    P.firstMeaning.safe P.secondMeaning.safe
    (smcp3_stepBarycenter_of_lintegral P.firstMeaning.safe P.secondMeaning.safe P.forwardMeaning.safe
      (Ch.Meaning.Safe.of_pure transform.evidence.pure (region := _))
      (Ch.Meaning.Safe.of_pure weight.evidence.pure (region := _))
      (smcp3_density_lintegral_qbs P transform weight (fun _ _ => ENNReal.one)
        (fun parameter function functionMeasurable => by
          rw [← preserves parameter function functionMeasurable]
          exact lintegral_congr _ fun _ => lintegral_congr _ fun _ => ENNReal.one_mul _)
        (fun parameter =>
          Measure.AE.mono (support parameter) fun value supported =>
            Measure.AE.mono supported fun auxiliaryValue supportedAt =>
              (smcp3Weight_balance environment currentType nextType auxiliaryType reverseType
                  P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
                  P.backwardDensity.exhibit transform auxiliaryValue value
                  (encoding.encode parameter) supportedAt).trans
                (ENNReal.one_mul _).symm)))

/-- `smcp3` for a map with a Jacobian: the weight also multiplies by `J`, the
factor by which `F` changes the references. `preserves` asks `F` to carry the
source references weighted by `J` to the target references, the equation
`((ν ⊗ ρ).withDensity J).map F = ν' ⊗ ρ'` read through integrals, so a wrong
`J` leaves it false. `support` is `smcp3Move`'s. -/
@[macro_inline] def smcp3JacobianMove {forward : (context, current) ⊢ Prob auxiliary}
    (P : Premises encoding.measurable first second forward backward firstReference
      secondReference forwardReference backwardReference)
    (transform : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType))
    (jacobian : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (preserves : P.Preserves transform fun parameter pair =>
      .finite (jacobian.eval (pair.2, pair.1, encoding.encode parameter)))
    (support : P.Support transform) :
    Templates.Encoded.MoveAnswer source environment count first second
      encoding :=
  let weight := smcp3JacobianWeight environment currentType nextType auxiliaryType reverseType
    P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
    P.backwardDensity.exhibit transform jacobian
  SMC.Templates.propagate (smcp3Sampler forward transform.value weight.value)
    P.firstMeaning.safe P.secondMeaning.safe
    (smcp3_stepBarycenter_of_lintegral P.firstMeaning.safe P.secondMeaning.safe P.forwardMeaning.safe
      (Ch.Meaning.Safe.of_pure transform.evidence.pure (region := _))
      (Ch.Meaning.Safe.of_pure weight.evidence.pure (region := _))
      (smcp3_density_lintegral_qbs P transform weight
        (fun parameter pair => .finite (jacobian.eval (pair.2, pair.1, encoding.encode parameter)))
        preserves (fun parameter =>
          Measure.AE.mono (support parameter) fun value supported =>
            Measure.AE.mono supported fun auxiliaryValue supportedAt =>
              smcp3JacobianWeight_balance environment currentType nextType auxiliaryType reverseType
                P.firstDensity.exhibit P.secondDensity.exhibit P.forwardDensity.exhibit
                P.backwardDensity.exhibit transform jacobian auxiliaryValue value
                (encoding.encode parameter)
                fun zero => by rw [supportedAt zero]; exact NNReal.mul_zero _)))

end Move

/-! ### Premises for moves with fixed-law proposals

A forward or backward program that does not read the lane's value is a program
over the context, weakened under one binder. `weakenedDensity` answers its
density premise with the unit density against its own law, held constant in the
bound value. With such references on both sides, the transform that swaps the
lane's value and the auxiliary preserves the references by Tonelli
(`swap_preserves`). -/

section FixedLaw

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)
open Density.Law (densityAt)
open Exact.Law.Continuous.Law (Scalar)

/-- The unit density as a pure scalar at an arbitrary context. -/
def unitScalar {context : Ctx} : Scalar context where
  value := ch% 1
  executable := rfl

/-- A probability program weakened under a bound value has the unit density
against its own QBS law, held constant in the bound value. -/
@[macro_inline] def weakenedDensityAt {X : Core.Law.QSpace} {context : Ctx}
    (encode : Hom X (Types.environment context)) (current ty : Ty)
    {program : Code context .prob ty} (programSafe : Ch.Meaning.Safe program Probability.Measure.Set.univ) :
    Core.Law.LawAnswer
      (densityAt (Weighted.Law.extendEncoding current encode) ty fun point =>
        Monad.Laws.embed .prob (Types.space ty) (meaning program programSafe (encode point.2)))
      (program.weaken current) :=
  Density.Law.weaken current
    ({ exhibit := unitScalar
       holds := by
         refine ⟨_,
           Hom.constant (Probability.QuasiBorel.Space.product (Types.space ty) X)
             Probability.QuasiBorel.SFinite.weightSpace ENNReal.one,
           Core.Law.lawDenotation program programSafe, ?_, ?_⟩
         · exact fun x => by
             have unitWeight :
                 Density.Law.sectionWeight
                     (Hom.constant (Probability.QuasiBorel.Space.product (Types.space ty) X)
                       Probability.QuasiBorel.SFinite.weightSpace ENNReal.one) x =
                   Hom.constant (Types.space ty) Probability.QuasiBorel.SFinite.weightSpace
                     ENNReal.one :=
               Hom.ext fun _ => rfl
             change Monad.Laws.embed .prob (Types.space ty)
               (meaning program programSafe (encode x)) = _
             rw [unitWeight, Probability.QuasiBorel.SFinite.weight_one]
             rfl
         · intro x value
           change ENNReal.finite (meaning (unitScalar (context := ty :: context)).value
             (unitScalar (context := ty :: context)).safe (value, encode x)) = ENNReal.one
           erw [Ch.Meaning.Safe.Rules.literal_apply]
           exact congrArg ENNReal.finite NNReal.ofRat_one } :
      Core.Law.LawAnswer
        (densityAt encode ty fun x =>
          Monad.Laws.embed .prob (Types.space ty) (meaning program programSafe (encode x)))
        program)

/-- The pure QBS transform `(x, u) ↦ (u, x)` at an arbitrary type. -/
def swapTransformVal {context : Ctx} (ty : Ty) : (context, ty, ty) ⊢ ty × ty :=
  ch% current, auxiliary ⊢ (auxiliary, current)

/-- `swapTransformVal` is safe everywhere. -/
@[trust_claim] theorem swapTransformVal_safe {context : Ctx} (ty : Ty) :
    Ch.Meaning.Safe (swapTransformVal (context := context) ty) Probability.Measure.Set.univ :=
  Ch.Meaning.Safe.pair (Ch.Meaning.Safe.var _) (Ch.Meaning.Safe.var _)

end FixedLaw
section Fixed

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {current : Ty} (currentType : FirstOrder current) {encoding : Encoding source environment}

/-- A kernel over the parameters, read at a parameter and a bound value by
ignoring the value. -/
noncomputable def constantReference {β : Type} {target : Space β}
    (reference : Kernel source target) : Kernel (Space.product source currentType.space) target :=
  reference.precomp Prod.fst (Space.first_measurable _ _)

/-- The unit density. -/
abbrev unitDensity {ty : Ty} {result : FirstOrder ty} {bound : Ctx}
    (boundEnvironment : FirstOrderContext bound) :
    ChurchValue (FirstOrderContext.cons result boundEnvironment) (.real .nonneg) :=
  Weighted.Unit.unitDensity (result := result) boundEnvironment

/-- The unit density is safe everywhere. -/
@[trust_claim] theorem unitDensity_safe {ty : Ty} {result : FirstOrder ty} {bound : Ctx}
    (boundEnvironment : FirstOrderContext bound) :
    Meaning.Safe (unitDensity (result := result) boundEnvironment).value
      Probability.Measure.Set.univ :=
  Weighted.Unit.unitDensity_safe (result := result) boundEnvironment

/-- A program weakened under the bound value has the unit density against its
own law, held constant in the bound value. -/
@[macro_inline] def weakenedDensity {ty : Ty} {result : FirstOrder ty} {program : context ⊢ Prob ty}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    Exact.Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) result .prob
      (program.rename (Renaming.weaken current))
      (constantReference currentType (meaning.kernel.precomp encoding.encode encoding.measurable))
      (Encoding.extend currentType (inner := encoding)) where
  exhibit := unitDensity (result := result) (FirstOrderContext.cons currentType environment)
  holds := by
    refine law_view_of
      (meaning.rename (Renaming.weaken current) (FirstOrderContext.cons currentType environment))
      ⟨fun _ _ => ENNReal.finite (NNReal.ofRat 1
          (by decide)), ⟨ENNRealMeasurable.constant _ _, fun input => ?_⟩,
        fun _ _ => by simp only [ChurchValue.eval, unitDensity, phrase_eval]; rfl⟩
    have one : ENNReal.finite (NNReal.ofRat 1
          (by decide)) = ENNReal.one := congrArg ENNReal.finite NNReal.ofRat_one
    change _ = _
    rw [one]
    change _ = Measure.withDensity _ (fun _ => ENNReal.one)
    rw [Measure.withDensity_one, constantReference, Kernel.precomp_apply, Kernel.precomp_apply,
      Kernel.precomp_apply]
    exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename meaning
        (Renaming.weaken current) (FirstOrderContext.cons currentType environment) _).trans
      (congrArg _ (Renaming.eval_weaken base input.2 (encoding.encode input.1)))
    exact Space.first_measurable _ _

variable {ty : Ty} (valueType : FirstOrder ty)

/-- The transform `(x, u) ↦ (u, x)`: the auxiliary becomes the new value and the
old value the backward auxiliary. -/
def swapTransform :
    ChurchValue (FirstOrderContext.cons valueType (FirstOrderContext.cons valueType environment))
      (.product valueType valueType) :=
  ⟨(ch% current, auxiliary ⊢ (auxiliary, current)),
    ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ .head) (ValueMeasurable.var _ (.tail .head))⟩⟩

/-- The swap preserves the product of a program's law with itself, held
constant in the bound value. This is the `preserves` premise of `smcp3Move`
when all four references are that law. -/
theorem swap_preserves {grade : Grade} {program : Code context grade ty}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment valueType program)
    (parameter : α) (function : ty.denote base × ty.denote base → ENNReal)
    (functionMeasurable : ENNRealMeasurable (Space.product valueType.space valueType.space)
      function) :
    lintegral ((meaning.kernel.precomp encode measurable) parameter) (fun value =>
        lintegral
          (constantReference valueType (meaning.kernel.precomp encode measurable)
            (parameter, value))
          (fun auxiliaryValue =>
            function ((swapTransform (environment := environment) valueType).eval
              (auxiliaryValue, value, encode parameter)))) =
      lintegral ((meaning.kernel.precomp encode measurable) parameter) (fun nextValue =>
        lintegral
          (constantReference valueType (meaning.kernel.precomp encode measurable)
            (parameter, nextValue))
          (fun reverseValue => function (nextValue, reverseValue))) := by
  have swapped : ∀ (auxiliaryValue value : ty.denote base) (input : Env base context),
      (swapTransform (environment := environment) valueType).eval (auxiliaryValue, value, input) =
        (auxiliaryValue, value) := by
    intro auxiliaryValue value input
    simp only [swapTransform, ChurchValue.eval, phrase_eval, Var.get]
  simp only [swapped]
  let finite := meaning.kernel_isSFinite.precomp encode measurable
  exact lintegral_lintegral_swap _ _ (finite.measure parameter) (finite.measure parameter)
    (function := fun pair => function (pair.2, pair.1))
    (functionMeasurable.comp (Space.swap_measurable _ _))

end Fixed
/-! ### One reference -/

section Preserving

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {current auxiliary reverse : Ty} {currentType : FirstOrder current} {count : Nat} [NeZero count]
  {encoding : Encoding source environment}

/-- Involutive / SMCP3 population transition rule (`Move first second (count := count)`):
transforms each particle `x` by drawing auxiliary `u ← forward`, applying a
deterministic map `(x', v) := f(x, u)`, and multiplying its weight by the
density ratio `π'(x') / π(x)` against a shared `reference` measure.

Takes `reference`, optional auxiliary `Prob` programs `forward` and `backward`
(defaulting to `pure ()`), pure map `f`, safe interpretations and exact
densities of `first` and `second` against `reference`, a measure-preservation
proof `preserves` carrying `reference ⊗ forward` to `reference ⊗ backward`
under `f`, and a zero-density `support` condition.

Surface usage inside `request m : Move first second (count := n) := by`:
`apply_rule smcp3 (reference := ...) (f := ...)`, discharging `preserves` and
`support` in cases. For maps with a nontrivial Jacobian factor, use
`smcp3Jacobian`. -/
@[api rules, macro_inline] def smcp3 {first second : context ⊢ Measure current}
    (reference : Kernel source currentType.space)
    (forward : context ⊢ Prob auxiliary := by exact (ch% pure ()))
    (backward : context ⊢ Prob reverse := by exact (ch% pure ()))
    (auxiliaryType : FirstOrder auxiliary := by repeat constructor)
    (reverseType : FirstOrder reverse := by repeat constructor)
    (f : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product currentType reverseType))
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType
      second)
    (firstDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin first reference
      encoding)
    (secondDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin second
      reference encoding)
    (forwardMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment auxiliaryType
      forward)
    (backwardMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment reverseType
      backward)
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product currentType.space reverseType.space) function →
        lintegral (reference parameter) (fun value =>
            lintegral
              (constantReference currentType
                (forwardMeaning.kernel.precomp encoding.encode encoding.measurable)
                (parameter, value))
              (fun auxiliaryValue =>
                function (f.eval (auxiliaryValue, value, encoding.encode parameter)))) =
          lintegral (reference parameter) (fun value =>
            lintegral
              (constantReference currentType
                (backwardMeaning.kernel.precomp encoding.encode encoding.measurable)
                (parameter, value))
              (fun reverseValue => function (value, reverseValue))))
    (support : ∀ parameter,
      (reference parameter).AE fun value =>
        (constantReference currentType
            (forwardMeaning.kernel.precomp encoding.encode encoding.measurable)
            (parameter, value)).AE
          fun auxiliaryValue =>
            firstDensity.exhibit.eval (value, encoding.encode parameter) = NNReal.zero →
              secondDensity.exhibit.eval
                  ((f.eval (auxiliaryValue, value, encoding.encode parameter)).1,
                    encoding.encode parameter) = NNReal.zero) :
    Templates.Encoded.MoveAnswer source environment count first second
      encoding :=
  smcp3Move ⟨firstMeaning, secondMeaning,
      forwardMeaning.rename (Renaming.weaken current)
        (FirstOrderContext.cons currentType environment),
      backwardMeaning.rename (Renaming.weaken current)
        (FirstOrderContext.cons currentType environment),
      firstDensity, secondDensity, weakenedDensity currentType forwardMeaning,
      weakenedDensity currentType backwardMeaning⟩ f preserves (fun parameter =>
      Measure.AE.mono (support parameter) fun _ supported =>
        Measure.AE.mono supported fun _ vanishes zero => by
          rcases NNReal.mul_eq_zero_iff.mp zero with source | unit
          · rw [vanishes source]
            exact NNReal.zero_mul _
          · simp only [ChurchValue.eval, weakenedDensity, unitDensity, phrase_eval] at unit
            exact absurd unit (nnrealLiteral_ne_zero _ (by decide)))

/-- Jacobian-weighted SMCP3 population transition rule
(`Move first second (count := count)`): transforms each particle `x` via
auxiliary draw `u ← forward` and map `(x', v) := f(x, u)` and multiplies its
weight by `J(x, u) · π'(x') / π(x)`, where `J` is a certified
`PairJacobianAnswer` accounting for the change of volume between
`reference ⊗ forward` and `reference ⊗ backward`.

Takes the same target, density, and `support` premises as `smcp3`, replacing
`preserves` with a `PairJacobianAnswer` premise `J` (discharged automatically
by `derive` for affine maps on `ℝ` and pairs thereof against Lebesgue
references).

Surface usage inside `request m : Move first second (count := n) := by`:
`apply_rule smcp3Jacobian (reference := ...) (f := ...)`, letting `derive`
solve densities and affine Jacobians automatically. -/
@[api rules, macro_inline] def smcp3Jacobian {first second : context ⊢ Measure current}
    (reference : Kernel source currentType.space)
    (forward : context ⊢ Prob auxiliary := by exact (ch% pure ()))
    (backward : context ⊢ Prob reverse := by exact (ch% pure ()))
    (auxiliaryType : FirstOrder auxiliary := by repeat constructor)
    (reverseType : FirstOrder reverse := by repeat constructor)
    (f : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product currentType reverseType))
    (firstMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType first)
    (secondMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment currentType
      second)
    (firstDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin first reference
      encoding)
    (secondDensity : Exact.Encoded.ChurchDensityAnswer source environment currentType .sfin second
      reference encoding)
    (forwardMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment auxiliaryType
      forward)
    (backwardMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment reverseType
      backward)
    (J : PairJacobianAnswer environment encoding.encode currentType auxiliaryType currentType
      reverseType f.value (fun parameter => reference parameter)
      (fun parameter =>
        (forwardMeaning.kernel.precomp encoding.encode encoding.measurable) parameter)
      (fun parameter => reference parameter) (fun parameter =>
        (backwardMeaning.kernel.precomp encoding.encode encoding.measurable) parameter))
    (support : ∀ parameter,
      (reference parameter).AE fun value =>
        (constantReference currentType
            (forwardMeaning.kernel.precomp encoding.encode encoding.measurable)
            (parameter, value)).AE
          fun auxiliaryValue =>
            firstDensity.exhibit.eval (value, encoding.encode parameter) = NNReal.zero →
              secondDensity.exhibit.eval
                  ((f.eval (auxiliaryValue, value, encoding.encode parameter)).1,
                    encoding.encode parameter) = NNReal.zero) :
    Templates.Encoded.MoveAnswer source environment count first second
      encoding :=
  smcp3JacobianMove (encoding := encoding) ⟨firstMeaning, secondMeaning,
      forwardMeaning.rename (Renaming.weaken current)
        (FirstOrderContext.cons currentType environment),
      backwardMeaning.rename (Renaming.weaken current)
        (FirstOrderContext.cons currentType environment),
      firstDensity, secondDensity,
      weakenedDensity (encoding := encoding) currentType forwardMeaning,
      weakenedDensity (encoding := encoding) currentType backwardMeaning⟩ f
    (J.exhibit : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.real .nonneg))
    (fun parameter function measurable => J.change f.evidence.pure parameter function measurable)
    (fun parameter =>
      Measure.AE.mono (support parameter) fun _ supported =>
        Measure.AE.mono supported fun _ vanishes zero => by
          rcases NNReal.mul_eq_zero_iff.mp zero with source | unit
          · rw [vanishes source]
            exact NNReal.zero_mul _
          · simp only [ChurchValue.eval, weakenedDensity, unitDensity, phrase_eval] at unit
            exact absurd unit (nnrealLiteral_ne_zero _ (by decide)))

end Preserving

end RePPL.Inference.SMC.SMCP3

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
