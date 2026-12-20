module
public import RePPL.Api
import RePPL.Inference.Core.Tactic.LoadFault
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Weighted.Estimators.Importance
public import RePPL.Inference.Exact.Presentation
import RePPL.Inference.Core.Rules
public import RePPL.Inference.Weighted.Lanewise.Mass
import RePPL.Distributions.Normal.LogDensity
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! Collapsed densities by exact summation.

A program draws a value, runs a finite block open in that value, and keeps the
value. The block's result is discarded, so the program's measure is the draw's
measure reweighted by the block's mass at each value. When the draw has a
density against a reference, the program's density is that density times the
mass. `collapsed` answers the density request from two premises: the draw's
density, which `derive` answers, and the block's mass, which the exact-block
compiler answers as Church code in the drawn value. The contract is proved once,
from `Measure.withDensity_withDensity`.

The Pluck fragment grammar cannot reach the design's frame: its flip threshold
is an `𝕀` literal or parameter, and a pixel's ownership probability is computed
from a real position, and Church has no value from the reals into `𝕀`. The
pixel here is its own small grammar: a Uniform draw compared in the reals with a
coverage that ignores the draw, then a score. `pixelsMass` answers a `vmap` of
such pixels with a product reduction over their two-term sums, linear in the
number of pixels. That product is the general `vmap` mass rule
(`Lanewise.vmapMassValue_mass`) with the pixel's two-term sum as the lane's
mass. Its obligations close by `rfl` on concrete code, and ask
purity of the values, coverage and likelihood alone, so no check walks the
product.

`collapsedPixels` is the density of a step that draws, runs such a frame and
keeps the draw, against any reference the draw has a density for, such as
Lebesgue measure: the draw's density times the frame's mass. `collapsedFrame`
is the one a bootstrap extension asks: against the draw's own law, the draw's
density is the unit (`ownDensity`). Both are registered here, so the goal
determines either, and `derive` answers the density premise of `importance` or
`mhBlock` at the step. `collapsedFrame` is registered at priority 2000, above
`collapsedPixels`, because `collapsedPixels` also matches a goal against the
draw's own law, and its premise then derives a ratio of the draw's density to
itself. -/

namespace RePPL.Inference.Weighted.Estimators.Collapsed

open Probability.Measure Probability.Discrete Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Exact.Presentation RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic RePPL.Inference.Density.Densities.Condition RePPL.Inference.Exact.Encoded

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Draw a value from `prior`, run `block` with that value in scope and return
the original draw. We discard the block's result but retain its effect on the
measure. The `spelling` attribute lets rules stated with two binds apply to
`Code.collapse`. -/
def Code.collapse {blockTy : Ty} {priorGrade blockGrade : Grade}
    (prior : Code context priorGrade ty) (block : Code (ty :: context) blockGrade blockTy) :
    Code context (Grade.join priorGrade (Grade.join blockGrade .prob)) ty :=
  ch% do
    let sampled ← prior
    let discarded ← block
    pure sampled

attribute [spelling] Code.collapse

/-- The collapsed program's first-order reading, from its draw's and its
block's. -/
@[trust_claim] theorem collapseInterpretation {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (priorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior)
    (blockMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) blockType block) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Code.collapse prior block) :=
  priorMeaning.bind (blockMeaning.bind ⟨Meaning.Safe.ret (Meaning.Safe.var _)⟩)

/-- The collapsed program's first-order kernel is its draw's kernel reweighted
by the block's mass, at any readings of the program, the draw and the block.
It reads the program's own law, through the bind and return readings, and
names no interpreter witness. -/
@[trust_claim] theorem kernel_collapse_apply {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (blockType : FirstOrder blockTy) {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (Code.collapse prior block))
    (priorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior)
    (blockMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) blockType block)
    (input : Env base context) :
    meaning.kernel input =
      (priorMeaning.kernel input).withDensity
        (fun sampled => blockMeaning.kernel (sampled, input) Set.univ) := by
  have keepDraw : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons blockType (FirstOrderContext.cons result environment)) result
      (.ret (.var (.tail .head))) := ⟨Meaning.Safe.ret (Meaning.Safe.var _)⟩
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply result meaning
      (blockMeaning.bind keepDraw) input).trans
    ?_
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  rw [Kernel.precomp_apply]
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_map_apply blockType
      (blockMeaning.bind keepDraw) keepDraw (sampled, input) setMeasurable).trans
    ?_
  have lookup : ∀ point : blockTy.denote base,
      Comparison.toAtomic result
          ((Types.lookup (.tail .head)).toFun
            ((Meaning.FirstOrder.Values.ofAtomicEnvironmentHom (FirstOrderContext.cons blockType
                (FirstOrderContext.cons result environment))).toFun
              (point, (sampled, input)))) = sampled := fun point =>
                (congrArg (Comparison.toAtomic result)
                    (Meaning.FirstOrder.Values.lookup_ofAtomicEnvironment
                      (FirstOrderContext.cons blockType (FirstOrderContext.cons result environment))
                      (.tail .head) (point, (sampled, input)))).trans
                  (Comparison.toAtomic_ofAtomic result sampled)
  refine (lintegral_congr (right := fun _ => Measure.dirac result.space sampled set) _ fun point =>
      congrArg (fun value => Measure.dirac result.space value set)
        ((congrArg (Comparison.toAtomic result) (Meaning.Safe.Values.var_apply _ _ _)).trans
          (lookup point))).trans
    ?_
  rw [lintegral_const]
  classical
  by_cases member : set sampled
  · rw [Measure.dirac_apply_of_mem _ _ setMeasurable member]
    simp only [ennrealIndicator, ennrealPiecewise, member, ite_true]
    exact ENNReal.one_mul _
  · rw [Measure.dirac_apply_of_not_mem _ _ setMeasurable member]
    simp only [ennrealIndicator, ennrealPiecewise, member, ite_false]
    exact ENNReal.zero_mul _

/-- Running a block and keeping the draw reweights the draw by the block's
mass. -/
theorem collapse_apply {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (priorMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior)
    (blockMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) blockType block)
    (input : Env base context) :
    (collapseInterpretation priorMeaning blockMeaning).kernel input =
      (priorMeaning.kernel input).withDensity
        (fun sampled => blockMeaning.kernel (sampled, input) Set.univ) :=
  kernel_collapse_apply result blockType (collapseInterpretation priorMeaning blockMeaning)
    priorMeaning blockMeaning input

/-- Exact collapsed-block density rule (`Density (Code.collapse prior block) reference`):
computes the Radon-Nikodym density of a prior draw `x ← prior` followed by a
discarded scored block `block x` by multiplying `prior`'s exact density at `x`
by `block x`'s exact total mass.

Produces four obligations: safety of `prior` and `block`, an exact
`Density prior reference` answer, and a `Mass block` answer over every drawn
value `x` (plus `FirstOrder blockTy`, inferred automatically).

Surface usage inside `request d : Density model ν := by`:
`apply_rule collapsed (priorDensity := ...) (mass := ...)`. For stochastic
density estimates when `block`'s exact mass is unavailable, use
`estimateCollapsed`. -/
@[api rules]
def collapsed {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy} {encoding : Encoding source environment}
    {reference : Kernel source result.space} (priorMeaning : Meaning.Safe prior Set.univ)
    (blockMeaning : Meaning.Safe block Set.univ)
    (priorDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment result priorGrade prior
      reference encoding)
    (mass : Exact.Encoded.MassAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) block
      (Encoding.extend result (inner := encoding)))
    (blockType : FirstOrder blockTy := by first | assumption | first_order) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result
      (Grade.join priorGrade (Grade.join blockGrade .prob)) (Code.collapse prior block) reference
      encoding where
  exhibit :=
    let density : Code (ty :: context) .prob (.real .nonneg) := priorDensity.exhibit
    let continuation :=
      (Importance.likelihoodBeneath (environment := environment) (result := result)
        mass.exhibit.value
        (mass.exhibit.toChurchValue
          (FirstOrderContext.cons result environment)).evidence.measurable).toCode
    let program : Code (ty :: context) .prob (.real .nonneg) :=
      ch% do
        let priorWeight ← density
        continuation
    program
  holds := by
    let mass := Exact.Integral.Kernel.massToKernel
      (e := FirstOrderContext.cons result environment) blockType mass
    let priorReading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result prior :=
      ⟨priorMeaning⟩
    let blockReading : Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (FirstOrderContext.cons result environment) blockType block := ⟨blockMeaning⟩
    obtain ⟨_, priorWitness, ⟨priorMeasurable, priorIsDensity⟩, priorRealizes⟩ :=
      law_view priorDensity
    obtain ⟨_, massWitness, massSatisfies, massRealizes⟩ := law_view mass
    let delivered : ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg) :=
      mass.exhibit
    have massAt : ∀ parameter sampled,
        blockReading.kernel (sampled, encoding.encode parameter) Set.univ =
          conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode
            parameter sampled := by
      intro parameter sampled
      refine Eq.trans ?_ (massRealizes (parameter, sampled)).symm
      refine Eq.trans ?_ (massSatisfies (parameter, sampled))
      exact ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm
    have realized :=
      (Importance.conditionChainRealizer (environment := environment) (result := result)
        delivered.evidence.measurable
        (⟨priorDensity.exhibit, priorRealizes⟩ : Realizer
          (Exact.Deterministic.churchDensityCode environment result encoding.encode)
          priorWitness)).realization
    refine law_view_of (collapseInterpretation priorReading blockReading)
      ⟨Importance.chainDensity
          (conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode)
          priorWitness,
        ⟨?_, fun parameter => ?_⟩, realized⟩
    · exact priorMeasurable.mul (ennreal_of_nnreal_measurable ((MeasurableMap.comp
        delivered.evidence.measurable
        (stepInput_measurable result encoding.encode encoding.measurable))))
    · have priorAt := priorIsDensity parameter
      rw [Kernel.precomp_apply] at priorAt
      rw [Kernel.precomp_apply, collapse_apply priorReading blockReading, priorAt]
      have weightMeasurable : ENNRealMeasurable result.space
          (conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode
            parameter) :=
        ennreal_of_nnreal_measurable ((MeasurableMap.comp delivered.evidence.measurable
          (Space.pair_measurable (MeasurableMap.identity result.space)
            (MeasurableMap.constant result.space environment.space (encoding.encode parameter)))))
      have densityMeasurable : ENNRealMeasurable result.space (priorWitness parameter) :=
        Kernel.jointly_measurable_slice priorMeasurable parameter
      change _ = (reference parameter).withDensity
        (fun sampled => ENNReal.mul (priorWitness parameter sampled)
          (conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode
            parameter
            sampled))
      rw [← Measure.withDensity_withDensity _ densityMeasurable weightMeasurable]
      exact congrArg _ (funext (massAt parameter))

/-! ### A pixel: a flip read from the context, then a score

The design's pixel draws its ownership with a probability computed from the
position, `flip (coverage position pixel)`, and scores the pixel. Church has no
value from the reals into the unit interval, so the probability cannot be a
flip threshold of the Pluck grammar. A pixel here compares a Uniform draw with
a nonnegative coverage read from the context, and its mass is the design's
two-term sum `c · L(true) + (1 − c) · L(false)`, with the coverage clamped at
one. -/

section Pixel

open Probability.Measure.Real (uniform01 UnitInterval uniform01_isProbability uniform01_real_initial)

variable {environment : FirstOrderContext context}

/-- The draw a threshold is read at when it ignores the draw. -/
def zeroDraw : RatIn .unitInterval := ⟨0, by decide⟩

/-- The settled draw, as a point of the draw's carrier. -/
noncomputable def zeroPoint : (Ty.real .unitInterval).denote base :=
  Values.literalPoint (place := .top) (.real .unitInterval) zeroDraw

/-- True when a Uniform draw falls below a nonnegative coverage. -/
def flipBelow (coverage : (context, 𝕀) ⊢ ℝ≥0) : context ⊢ Prob 𝔹 :=
  ch% do
    let draw ← uniform
    return draw < coverage

/-- A pixel: draw the ownership, score it, and return it. -/
def pixelCode (coverage : (context, 𝕀) ⊢ ℝ≥0) (likelihood : (context, 𝔹) ⊢ ℝ≥0) :
    Code context .sfin .bool :=
  ch% do
    let owned ← flipBelow coverage
    score (likelihood owned)
    return owned

/-- The coverage read outside the draw. -/
@[implicit_reducible] def settled (coverage : (context, 𝕀) ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  coverage.subst (Substitution.single (ch% zeroDraw))

/-- The mass of ownership: the coverage, clamped at one. -/
@[implicit_reducible] def chanceTrue (coverage : context ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  ch% if 1 < coverage then 1 else coverage

/-- The mass of background: one minus the coverage, and zero above one. -/
@[implicit_reducible] def chanceFalse (coverage : context ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  ch% if 1 < coverage then 0 else toNNReal (1 - coverage)

/-- The likelihood at a known ownership. -/
@[implicit_reducible] def likelihoodAt (likelihood : (context, 𝔹) ⊢ ℝ≥0) (owned : Bool) :
    context ⊢ ℝ≥0 :=
  likelihood.subst (Substitution.single (ch% owned))

/-- A pixel's mass: `c · L(true) + (1 − c) · L(false)`. -/
def pixelMass (coverage : (context, 𝕀) ⊢ ℝ≥0) (likelihood : (context, 𝔹) ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  ch% chanceTrue (settled coverage) * likelihoodAt likelihood true +
    chanceFalse (settled coverage) * likelihoodAt likelihood false

theorem flipReturn_pure
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg)) :
    Pure (context := (.real .unitInterval) :: context)
      (.lt .all (.widen rfl (.var .head)) (.widen rfl coverage.value)) :=
  Bool.and_eq_true_iff.mpr ⟨rfl, coverage.evidence.pure⟩

theorem flipReturn_measurable
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg)) :
    ValueMeasurable (FirstOrderContext.cons (.real .unitInterval) environment) .bool
      (.lt .all (.widen rfl (.var .head)) (.widen rfl coverage.value))
      (flipReturn_pure (environment := environment) coverage) :=
  ValueMeasurable.binary (.lt .all)
    (ValueMeasurable.unary (.widen rfl)
      (ValueMeasurable.var (FirstOrderContext.cons (.real .unitInterval) environment) .head))
    (ValueMeasurable.unary (.widen rfl) coverage.evidence.measurable)

/-- The flip's first-order reading: a Uniform draw and a pure comparison. -/
@[trust_claim] theorem flipInterpretation
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg)) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .bool (flipBelow coverage.value) :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.uniform (o := (.real .unitInterval))).bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
      (flipReturn_pure (environment := environment) coverage))

open Classical in
/-- The flip's law at `true`: the settled coverage, clamped at one, when the
coverage ignores the draw. -/
theorem flip_true
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg))
    (still : ∀ draw input, coverage.eval (draw, input) = coverage.eval (zeroPoint, input))
    (input : Env base context) :
    (flipInterpretation (environment := environment) coverage).kernel input (Set.singleton true) =
      if Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal (coverage.eval (zeroPoint, input))) then
        ENNReal.one
      else ENNReal.finite (coverage.eval (zeroPoint, input)) := by
  let level := coverage.eval (zeroPoint, input)
  have returned : MeasurableMap (FirstOrder.real .unitInterval).space FirstOrder.bool.space
      (fun point =>
        Phrase.eval base _ (flipReturn_pure (environment := environment) coverage)
          (point, input)) := by
    intro set measurable
    exact MeasurableMap.comp (flipReturn_measurable (environment := environment) coverage)
      (Space.pair_measurable (MeasurableMap.identity (FirstOrder.real .unitInterval).space)
        (MeasurableMap.constant (FirstOrder.real .unitInterval).space environment.space input))
      measurable
  refine (congrArg (fun measure => measure (Set.singleton true))
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
        (flipReturn_pure (environment := environment) coverage)
        (flipInterpretation (environment := environment) coverage)
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
          (flipReturn_pure (environment := environment) coverage))
        input returned)).trans
    ?_
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.map_apply _ _ _ (Space.discrete_measurable _)).trans ?_
  have same : Set.preimage
        (fun sampled : UnitInterval =>
          Phrase.eval base _ (flipReturn_pure (environment := environment) coverage)
            (sampled, input))
        (Set.singleton true) =
      fun sampled : UnitInterval =>
        Probability.Real.Construction.Dedekind.lt sampled.val
          (Probability.Real.NNReal.toReal level) := by
    apply Set.ext
    intro sampled
    change (Phrase.lt .all (.widen rfl (.var .head)) (.widen rfl coverage.value)).eval base _
      (sampled, input) = true ↔ _
    simp only [phrase_eval, Var.get]
    change base.lt sampled.val (coverage.eval (sampled, input)).val = true ↔ _
    rw [still]
    simp [base, boolIndicator]
    rfl
  refine (congrArg (fun set => uniform01 set) same).trans ?_
  by_cases above : Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
      (Probability.Real.NNReal.toReal level)
  · rw [ite_eq_left above]
    have whole : (fun sampled : UnitInterval =>
          Probability.Real.Construction.Dedekind.lt sampled.val
            (Probability.Real.NNReal.toReal level)) = Set.univ := Set.ext fun sampled =>
      ⟨fun _ => True.intro,
        fun _ => Probability.Real.Construction.Dedekind.lt_of_le_of_lt sampled.property.2 above⟩
    rw [whole]
    exact uniform01_isProbability.univ_eq_one
  · rw [ite_eq_right above]
    have atMostOne : Probability.Real.Construction.Dedekind.le
        (Probability.Real.NNReal.toReal level) Probability.Real.Construction.Dedekind.one := by
      rcases Probability.Real.Construction.Dedekind.le_total (Probability.Real.NNReal.toReal level)
          Probability.Real.Construction.Dedekind.one with below | over
      · exact below
      · exact Classical.byContradiction fun notBelow => above ⟨over, notBelow⟩
    exact (uniform01_real_initial _ atMostOne).trans (ENNReal.ofReal_toReal_finite level)

/-- The flip's two outcomes carry all of its mass. -/
private theorem flip_normalized
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg))
    (input : Env base context) :
    ENNReal.add
        ((flipInterpretation (environment := environment) coverage).kernel input
          (Set.singleton false))
        ((flipInterpretation (environment := environment) coverage).kernel input
          (Set.singleton true)) = ENNReal.one := by
  have probability : Measure.IsProbability
      ((flipInterpretation (environment := environment) coverage).kernel input) :=
    (flipInterpretation (environment := environment) coverage).kernel_isProbability input
  have split := lintegral_bool
    ((flipInterpretation (environment := environment) coverage).kernel input) (fun _ => ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, ENNReal.mul_one, ENNReal.mul_one] at split
  exact split.symm.trans probability.univ_eq_one

open Classical in
/-- The flip's law at `false`: one minus the settled coverage, and zero when
the coverage exceeds one. -/
theorem flip_false
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg))
    (still : ∀ draw input, coverage.eval (draw, input) = coverage.eval (zeroPoint, input))
    (input : Env base context) :
    (flipInterpretation (environment := environment) coverage).kernel input (Set.singleton false) =
      if Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal (coverage.eval (zeroPoint, input))) then
        ENNReal.zero
      else
        ENNReal.ofReal (Probability.Real.Construction.Dedekind.sub
          Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal (coverage.eval (zeroPoint, input)))) := by
  let level := coverage.eval (zeroPoint, input)
  have onTrue := flip_true (environment := environment) coverage still input
  have total := flip_normalized (environment := environment) coverage input
  by_cases above : Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
      (Probability.Real.NNReal.toReal level)
  · rw [ite_eq_left above]
    rw [onTrue, ite_eq_left above] at total
    apply ENNReal.add_right_cancel_of_finite (factor := ENNReal.one)
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_finite Probability.Real.Construction.Dedekind.one)
    rw [total, ENNReal.zero_add]
  · rw [ite_eq_right above]
    rw [onTrue, ite_eq_right above] at total
    have atMostOne : Probability.Real.Construction.Dedekind.le
        (Probability.Real.NNReal.toReal level) Probability.Real.Construction.Dedekind.one := by
      rcases Probability.Real.Construction.Dedekind.le_total (Probability.Real.NNReal.toReal level)
          Probability.Real.Construction.Dedekind.one with below | over
      · exact below
      · exact Classical.byContradiction fun notBelow => above ⟨over, notBelow⟩
    apply ENNReal.add_right_cancel_of_finite (factor := ENNReal.finite level)
      (ENNReal.ofReal_toReal_finite level ▸
        ENNReal.ofReal_finite (Probability.Real.NNReal.toReal level))
    rw [total]
    calc
      ENNReal.one = ENNReal.ofReal Probability.Real.Construction.Dedekind.one :=
        ENNReal.ofReal_one.symm
      _ = ENNReal.ofReal (Probability.Real.Construction.Dedekind.add
        (Probability.Real.Construction.Dedekind.sub Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal level))
        (Probability.Real.NNReal.toReal level)) := by
        rw [Probability.Real.Construction.Dedekind.sub_add_cancel]
      _ = ENNReal.add
          (ENNReal.ofReal (Probability.Real.Construction.Dedekind.sub
            Probability.Real.Construction.Dedekind.one (Probability.Real.NNReal.toReal level)))
          (ENNReal.ofReal (Probability.Real.NNReal.toReal level)) :=
        ENNReal.ofReal_add (Probability.Real.Construction.Dedekind.sub_nonnegative atMostOne)
          level.property
      _ = _ := congrArg _ (ENNReal.ofReal_toReal_finite level)

/-- A conditional value evaluates its selected arm. -/
private theorem eval_ite {outer : Ctx} {ty : Ty} (condition : outer ⊢ 𝔹) (left right : outer ⊢ ty)
    (pure : Pure (Val.ite condition left right)) (input : Env base outer) :
    (Val.ite condition left right).eval base pure input =
      cond (condition.eval base (Pure.left pure) input)
        (left.eval base (Pure.left (Pure.right pure)) input)
        (right.eval base (Pure.right (Pure.right pure)) input) := by
  simp only [phrase_eval]
  cases condition.eval base (Pure.left pure) input <;> rfl

/-- The coverage read at the settled draw. -/
theorem settled_eval (environment : FirstOrderContext context) (coverage : (context, 𝕀) ⊢ ℝ≥0)
    (coveragePure : Pure coverage) (pure : Pure (settled coverage)) (input : Env base context) :
    (settled coverage).eval base pure input =
      coverage.eval base coveragePure (zeroPoint, input) := by
  change (coverage.subst (Substitution.single (.rat .unitInterval zeroDraw))).eval base pure input = _
  rw [eval_subst_pure coveragePure _ (fun bound => by
    cases bound with
    | head => rfl
    | tail inner => exact (environment.lookup inner).total)]
  rw [Substitution.eval_single base _ rfl]
  simp only [phrase_eval] <;> rfl

/-- The likelihood read at a known ownership. -/
theorem likelihoodAt_eval (environment : FirstOrderContext context)
    (likelihood : (context, 𝔹) ⊢ ℝ≥0) (likelihoodPure : Pure likelihood) (owned : Bool)
    (pure : Pure (likelihoodAt likelihood owned)) (input : Env base context) :
    (likelihoodAt likelihood owned).eval base pure input =
      likelihood.eval base likelihoodPure (owned, input) := by
  change (likelihood.subst (Substitution.single (.bool owned))).eval base pure input = _
  rw [eval_subst_pure likelihoodPure _ (fun bound => by
    cases bound with
    | head => rfl
    | tail inner => exact (environment.lookup inner).total)]
  rw [Substitution.eval_single base _ rfl]
  simp only [phrase_eval] <;> rfl

open Classical in
theorem chanceTrue_eval (coverage : context ⊢ ℝ≥0) (pure : Pure (chanceTrue coverage))
    (coveragePure : Pure coverage) (input : Env base context) :
    ENNReal.finite ((chanceTrue coverage).eval base pure input) =
      if Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)) then
        ENNReal.one
      else ENNReal.finite (coverage.eval base coveragePure input) := by
  unfold chanceTrue
  rw [eval_ite]
  simp only [phrase_eval]
  change ENNReal.finite (cond (Probability.Measure.boolIndicator
      (fun value => Probability.Real.Construction.Dedekind.lt value
        (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)))
      (Probability.Real.Construction.Dedekind.selection.ofRat 1)) _ _) = _
  rw [Probability.Real.Construction.Dedekind.ofRat_one]
  by_cases above : Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
      (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input))
  · have holds : Probability.Measure.boolIndicator
          (fun value =>
            Probability.Real.Construction.Dedekind.lt value
              (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)))
          Probability.Real.Construction.Dedekind.one = true := decide_eq_true above
    rw [ite_eq_left above, holds]
    exact congrArg ENNReal.finite
      (Probability.Real.NNReal.ext (Probability.Real.Construction.Dedekind.ofRat_one))
  · have fails : Probability.Measure.boolIndicator
          (fun value =>
            Probability.Real.Construction.Dedekind.lt value
              (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)))
          Probability.Real.Construction.Dedekind.one = false := decide_eq_false above
    rw [ite_eq_right above, fails]
    rfl

open Classical in
theorem chanceFalse_eval (coverage : context ⊢ ℝ≥0) (pure : Pure (chanceFalse coverage))
    (coveragePure : Pure coverage) (input : Env base context) :
    ENNReal.finite ((chanceFalse coverage).eval base pure input) =
      if Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)) then
        ENNReal.zero
      else
        ENNReal.ofReal (Probability.Real.Construction.Dedekind.sub
          Probability.Real.Construction.Dedekind.one
          (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input))) := by
  unfold chanceFalse
  rw [eval_ite]
  simp only [phrase_eval]
  change ENNReal.finite (cond (Probability.Measure.boolIndicator
      (fun value => Probability.Real.Construction.Dedekind.lt value
        (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)))
      (Probability.Real.Construction.Dedekind.selection.ofRat 1)) _ _) = _
  rw [Probability.Real.Construction.Dedekind.ofRat_one]
  by_cases above : Probability.Real.Construction.Dedekind.lt Probability.Real.Construction.Dedekind.one
      (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input))
  · have holds : Probability.Measure.boolIndicator
          (fun value =>
            Probability.Real.Construction.Dedekind.lt value
              (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)))
          Probability.Real.Construction.Dedekind.one = true := decide_eq_true above
    rw [ite_eq_left above, holds]
    exact congrArg ENNReal.finite Probability.Real.NNReal.ofRat_zero
  · have fails : Probability.Measure.boolIndicator
          (fun value =>
            Probability.Real.Construction.Dedekind.lt value
              (Probability.Real.NNReal.toReal (coverage.eval base coveragePure input)))
          Probability.Real.Construction.Dedekind.one = false := decide_eq_false above
    rw [ite_eq_right above, fails]
    exact congrArg (fun real => ENNReal.ofReal (Probability.Real.Construction.Dedekind.sub real _))
      Probability.Real.Construction.Dedekind.ofRat_one

/-- The pixel's first-order reading: the flip, conditioned by the likelihood. -/
@[trust_claim] theorem pixelInterpretation
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg))
    (likelihood : ChurchValue (FirstOrderContext.cons .bool environment) (.real .nonneg)) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment .bool
      (pixelCode coverage.value likelihood.value) :=
  (flipInterpretation (environment := environment) coverage).bind
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.score likelihood.evidence.pure).bind
      ⟨Meaning.Safe.ret (Meaning.Safe.var _)⟩)

open Classical in
/-- A pixel's mass is the delivered two-term sum, when its coverage ignores the
draw. -/
theorem pixel_mass
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) environment)
      (.real .nonneg))
    (likelihood : ChurchValue (FirstOrderContext.cons .bool environment) (.real .nonneg))
    (still : ∀ draw input, coverage.eval (draw, input) = coverage.eval (zeroPoint, input))
    (pure : Pure (pixelMass coverage.value likelihood.value)) (input : Env base context) :
    (pixelInterpretation (environment := environment) coverage likelihood).kernel input Set.univ =
      ENNReal.finite ((pixelMass coverage.value likelihood.value).eval base pure input) := by
  have trueTerm : Pure (chanceTrue (settled coverage.value)) := Pure.left (Pure.left pure)
  have falseTerm : Pure (chanceFalse (settled coverage.value)) := Pure.left (Pure.right pure)
  have settledPure : Pure (settled coverage.value) := Pure.right (Pure.right trueTerm)
  have onTrue : Pure (likelihoodAt likelihood.value true) := Pure.right (Pure.left pure)
  have onFalse : Pure (likelihoodAt likelihood.value false) := Pure.right (Pure.right pure)
  symm
  simp only [pixelMass, phrase_eval]
  change ENNReal.add
      (ENNReal.mul (ENNReal.finite ((chanceTrue (settled coverage.value)).eval base trueTerm input))
        (ENNReal.finite ((likelihoodAt likelihood.value true).eval base onTrue input)))
      (ENNReal.mul (ENNReal.finite ((chanceFalse (settled coverage.value)).eval base falseTerm input))
        (ENNReal.finite ((likelihoodAt likelihood.value false).eval base onFalse input))) = _
  rw [chanceTrue_eval _ trueTerm settledPure, chanceFalse_eval _ falseTerm settledPure,
    likelihoodAt_eval environment _ likelihood.evidence.pure,
    likelihoodAt_eval environment _ likelihood.evidence.pure,
    settled_eval environment _ coverage.evidence.pure]
  have law : (pixelInterpretation (environment := environment) coverage likelihood).kernel input =
      ((flipInterpretation (environment := environment) coverage).kernel input).withDensity
        (fun sampled =>
          ENNReal.finite (likelihood.value.eval base likelihood.evidence.pure (sampled, input))) :=
    Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_condition_apply _
      (flipInterpretation (environment := environment) coverage)
      ((⟨Meaning.Safe.score (Meaning.Safe.of_pure likelihood.evidence.pure _)⟩ :
          Meaning.Safe.FirstOrder.FirstOrderInterpretation
            (FirstOrderContext.cons .bool environment) .unit (.score likelihood.value)).bind
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret rfl))
      likelihood.evidence.pure input
  rw [law]
  symm
  refine (Measure.withDensity_apply _ _ (Space.discrete_measurable _)).trans ?_
  refine (congrArg (fun measure => lintegral measure _) (Measure.restrict_univ _)).trans ?_
  refine (lintegral_bool _ _).trans ?_
  refine (RePPL.Ch.Carrier.Space.congrBoth
      (fun onFalse onTrue => ENNReal.add (ENNReal.mul onFalse _) (ENNReal.mul onTrue _))
      (flip_false (environment := environment) coverage still input)
      (flip_true (environment := environment) coverage still input)).trans
    ?_
  exact ENNReal.add_comm _ _

end Pixel

/-! ### Pixels: one per entry of a tensor

The design's scene maps a pixel over the image. The block is `vmap values
pixel`, and its mass is `∏ i, pixelMass` read at each entry, which the emitted
code computes as a product reduction over a tabulated two-term sum. It is linear
in the number of pixels. -/

section Pixels

variable {environment : FirstOrderContext context} {shape : Shape} {argument : Ty}

/-- The image's mass: the product over pixels of each pixel's two-term sum. It
is the general `vmap` mass rule's product (`vmapMassValue`), with the pixel's
mass as the lane's. -/
def pixelsMassValue (values : context ⊢ argument^shape)
    (coverage : Val ((.real .unitInterval) :: argument :: context) (.real .nonneg))
    (likelihood : Val (.bool :: argument :: context) (.real .nonneg)) : context ⊢ ℝ≥0 :=
  Weighted.Lanewise.Mass.vmapMassValue values (pixelMass coverage likelihood)

/-- A coverage that is its settled reading, weakened past the draw, ignores the
draw. -/
theorem still_of_independent {outer : Ctx} {outerEnvironment : FirstOrderContext outer}
    (coverage : ChurchValue (FirstOrderContext.cons (.real .unitInterval) outerEnvironment)
      (.real .nonneg))
    (independent : coverage.value =
      (settled coverage.value).rename (Renaming.weaken (.real .unitInterval)))
    (draw : (Ty.real .unitInterval).denote base) (input : Env base outer) :
    coverage.eval (draw, input) = coverage.eval (zeroPoint, input) := by
  have renamedPure : Pure
      ((settled coverage.value).rename (Renaming.weaken (.real .unitInterval))) :=
    independent ▸ coverage.evidence.pure
  have settledPure : Pure (settled coverage.value) :=
    ((settled coverage.value).admitted_rename _).symm.trans renamedPure
  have read : ∀ point,
      coverage.eval (point, input) =
        (settled coverage.value).eval base settledPure input := fun point => by
    refine (RePPL.Distributions.Normal.LogDensity.eval_congr independent coverage.evidence.pure renamedPure (point, input)).trans ?_
    have renamed := congrFun
      (Phrase.eval_rename base (settled coverage.value) (Renaming.weaken (.real .unitInterval))
        renamedPure)
      (point, input)
    simp only [JDen.comap, Renaming.eval_weaken] at renamed
    exact renamed
  exact (read draw).trans (read zeroPoint).symm

/-- The pixels' first-order reading: one pixel per entry of the tensor. -/
@[trust_claim] theorem pixelsInterpretation (argumentType : FirstOrder argument)
    (values : ChurchValue environment (.tensor shape argumentType))
    (coverage : ChurchValue
      (FirstOrderContext.cons (.real .unitInterval)
        (FirstOrderContext.cons argumentType environment))
      (.real .nonneg))
    (likelihood : ChurchValue
      (FirstOrderContext.cons .bool (FirstOrderContext.cons argumentType environment))
      (.real .nonneg)) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.tensor shape .bool)
      (Code.vmap values.value (pixelCode coverage.value likelihood.value)) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.vmap argumentType values.evidence.pure
    (pixelInterpretation (environment := FirstOrderContext.cons argumentType environment) coverage
      likelihood)

/-- The pixels' mass is the delivered product of two-term sums. -/
theorem pixels_mass (argumentType : FirstOrder argument)
    (values : ChurchValue environment (.tensor shape argumentType))
    (coverage : ChurchValue
      (FirstOrderContext.cons (.real .unitInterval)
        (FirstOrderContext.cons argumentType environment))
      (.real .nonneg))
    (likelihood : ChurchValue
      (FirstOrderContext.cons .bool (FirstOrderContext.cons argumentType environment))
      (.real .nonneg))
    (independent : coverage.value =
      (settled coverage.value).rename (Renaming.weaken (.real .unitInterval)))
    (pixelPure : Pure (pixelMass coverage.value likelihood.value))
    (pure : Pure (pixelsMassValue values.value coverage.value likelihood.value))
    (input : Env base context) :
    ENNReal.finite
        ((pixelsMassValue values.value coverage.value likelihood.value).eval base pure input) =
      (pixelsInterpretation argumentType values coverage likelihood).kernel input Set.univ := by
  refine (Weighted.Lanewise.Mass.vmapMassValue_mass argumentType values.evidence.measurable
      (pixelInterpretation (environment := FirstOrderContext.cons argumentType environment) coverage
        likelihood).graded
      pixelPure pure input fun _ =>
        pixel_mass (environment := FirstOrderContext.cons argumentType environment) coverage
          likelihood
          (still_of_independent
            (outerEnvironment := FirstOrderContext.cons argumentType environment) coverage
            independent)
          pixelPure _).trans
    ?_
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_vmap_apply argumentType
      (pixelsInterpretation argumentType values coverage likelihood)
      (pixelInterpretation (environment := FirstOrderContext.cons argumentType environment) coverage
        likelihood)
      values.evidence.pure input]
  rfl

/-- The values' evidence, rebuilt from their syntax. -/
noncomputable def builtValue {outer : Ctx} {ty : Ty} {outerEnvironment : FirstOrderContext outer}
    (result : FirstOrder ty) (value : outer ⊢ ty) (buildable : Buildable value) :
    ChurchValue outerEnvironment result :=
  ⟨value,
    ⟨Buildable.pure result buildable,
      Meaning.Measurable.Evidence.valueMeasurable _ result value (Buildable.pure result buildable)⟩⟩

/-- The pixels' first-order reading, from buildable values. -/
@[trust_claim] theorem builtPixels (argumentType : FirstOrder argument)
    (values : context ⊢ argument^shape)
    (coverage : Val ((.real .unitInterval) :: argument :: context) (.real .nonneg))
    (likelihood : Val (.bool :: argument :: context) (.real .nonneg))
    (valuesBuildable : Buildable values) (coverageBuildable : Buildable coverage)
    (likelihoodBuildable : Buildable likelihood) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.tensor shape .bool)
      (Code.vmap values (pixelCode coverage likelihood)) :=
  pixelsInterpretation argumentType (builtValue _ values valuesBuildable)
    (builtValue _ coverage coverageBuildable) (builtValue _ likelihood likelihoodBuildable)

/-- Replacing the newest variable by a pure value is pure at every variable of a
first-order context. -/
theorem single_pure {outer : Ctx} {bound : Ty} (outerEnvironment : FirstOrderContext outer)
    {replacement : outer ⊢ bound} (replacementPure : Pure replacement) :
    ∀ {ty : Ty} (boundVar : Var (bound :: outer) ty),
      Pure (Substitution.single replacement boundVar)
  | _, .head => replacementPure
  | _, .tail boundVar => FirstOrder.total (outerEnvironment.lookup boundVar)

/-- A pixel's mass is pure when its coverage and likelihood are. -/
theorem pixelMass_pure (contextEnvironment : FirstOrderContext context)
    (argumentType : FirstOrder argument)
    {coverage : Val ((.real .unitInterval) :: argument :: context) (.real .nonneg)}
    {likelihood : Val (.bool :: argument :: context) (.real .nonneg)} (coveragePure : Pure coverage)
    (likelihoodPure : Pure likelihood) : Pure (pixelMass coverage likelihood) := by
  have outer := FirstOrderContext.cons argumentType contextEnvironment
  have settledPure : Pure (settled coverage) := subst_pure coveragePure _ (single_pure outer rfl)
  have truePure : Pure (likelihoodAt likelihood true) :=
    subst_pure likelihoodPure _ (single_pure outer rfl)
  have falsePure : Pure (likelihoodAt likelihood false) :=
    subst_pure likelihoodPure _ (single_pure outer rfl)
  simp only [Core.Pure] at settledPure truePure falsePure ⊢
  simp only [pixelMass, chanceTrue, chanceFalse, Phrase.admitted, settledPure, truePure, falsePure,
    Bool.and_self]

/-- The pixels' mass is pure when the values and a pixel's mass are. -/
theorem pixelsMassValue_pure (contextEnvironment : FirstOrderContext context)
    {values : context ⊢ argument^shape}
    {coverage : Val ((.real .unitInterval) :: argument :: context) (.real .nonneg)}
    {likelihood : Val (.bool :: argument :: context) (.real .nonneg)} (valuesPure : Pure values)
    (pixelPure : Pure (pixelMass coverage likelihood)) :
    Pure (pixelsMassValue values coverage likelihood) :=
  Weighted.Lanewise.Mass.vmapMassValue_pure contextEnvironment valuesPure pixelPure

/-- The pixels' mass as delivered Church value, with its evidence. -/
def pixelsMassChurch (argumentType : FirstOrder argument) (values : context ⊢ argument^shape)
    (coverage : Val ((.real .unitInterval) :: argument :: context) (.real .nonneg))
    (likelihood : Val (.bool :: argument :: context) (.real .nonneg))
    (independent : coverage = (settled coverage).rename (Renaming.weaken (.real .unitInterval)))
    (valuesBuildable : Buildable values) (coverageBuildable : Buildable coverage)
    (likelihoodBuildable : Buildable likelihood) (pixelPure : Pure (pixelMass coverage likelihood))
    (pure : Pure (pixelsMassValue values coverage likelihood)) :
    ChurchValue environment (.real .nonneg) where
  value := pixelsMassValue values coverage likelihood
  evidence :=
    ⟨pure, by
      change MeasurableMap environment.space (realSpace .nonneg) _

      apply Probability.Inference.weight_measurable_of_finite
      rw [show (fun input =>
            ENNReal.finite ((pixelsMassValue values coverage likelihood).eval base pure input)) =
          fun input =>
            (builtPixels (environment := environment) argumentType values coverage likelihood
                valuesBuildable coverageBuildable likelihoodBuildable).kernel
              input Set.univ
          from funext (pixels_mass argumentType (builtValue _ values valuesBuildable)
            (builtValue _ coverage coverageBuildable) (builtValue _ likelihood likelihoodBuildable)
            independent pixelPure pure)]
      exact (builtPixels argumentType values coverage likelihood valuesBuildable coverageBuildable
          likelihoodBuildable).kernel.measurable
        (Space.univ _)⟩

/-- A block of pixels, one per entry of a tensor, answered with its mass as a
Church product of two-term sums. The obligations close by computation: the
block is a `vmap` of pixels, the coverage ignores the draw, and the values are
buildable. -/
def pixelsMass {α : Type} {parameters : Space α} {encoding : Encoding parameters environment}
    {block : Code context .sfin (.tensor shape .bool)} {values : context ⊢ argument^shape}
    {coverage : Val ((.real .unitInterval) :: argument :: context) (.real .nonneg)}
    {likelihood : Val (.bool :: argument :: context) (.real .nonneg)}
    (shaped : block = Code.vmap values (pixelCode coverage likelihood) := by rfl)
    (argumentType : FirstOrder argument := by first_order)
    (independent : coverage =
      (settled coverage).rename (Renaming.weaken (.real .unitInterval)) := by rfl)
    (valuesBuildable : Buildable values := by rfl)
    (coverageBuildable : Buildable coverage := by rfl)
    (likelihoodBuildable : Buildable likelihood := by rfl) (valuesPure : Pure values := by rfl)
    (coveragePure : Pure coverage := by rfl) (likelihoodPure : Pure likelihood := by rfl) :
    Exact.Encoded.MassAnswer parameters environment block encoding where
  exhibit := Exact.Law.Continuous.Law.Scalar.ofChurchValue (environment := environment) <|
    pixelsMassChurch argumentType values coverage likelihood independent valuesBuildable
    coverageBuildable likelihoodBuildable
    (pixelMass_pure environment argumentType coveragePure likelihoodPure)
    (pixelsMassValue_pure environment valuesPure
      (pixelMass_pure environment argumentType coveragePure likelihoodPure))
  holds := by
    refine (Exact.Integral.Kernel.massToLaw (e := environment) (o := .tensor shape .bool)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    have pixelPure := pixelMass_pure environment argumentType coveragePure likelihoodPure
    have pure := pixelsMassValue_pure environment valuesPure pixelPure
    subst shaped
    let interpretation := builtPixels (environment := environment) argumentType values coverage
      likelihood valuesBuildable coverageBuildable likelihoodBuildable
    refine law_view_of interpretation
      ⟨fun parameter =>
          lintegral (interpretation.kernel (encoding.encode parameter)) (fun _ => ENNReal.one),
        fun _ => rfl, fun parameter => ?_⟩
    show ENNReal.finite
        ((pixelsMassValue values coverage likelihood).eval base pure (encoding.encode parameter)) =
      lintegral (interpretation.kernel (encoding.encode parameter)) (fun _ => ENNReal.one)
    refine (pixels_mass (environment := environment) argumentType
        (builtValue _ values valuesBuildable) (builtValue _ coverage coverageBuildable)
        (builtValue _ likelihood likelihoodBuildable) independent pixelPure pure
        (encoding.encode parameter)).trans
      ?_
    exact ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm

end Pixels

/-! ### Against the draw's own law

A bootstrap extension draws from the step's first computation and weights the
draw by the step's density against that draw's law. For a step that draws,
runs a frame of pixels open in the draw, and keeps the draw, the density is the
frame's mass alone: the draw has unit density against its own law. -/

section Own

variable {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {encoding : Encoding source environment}

/-- The unit density, as a value beneath the draw. -/
def unitBeneath (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ChurchValue (FirstOrderContext.cons result environment) (.real .nonneg) :=
  ⟨ch% 1, ⟨rfl, ValueMeasurable.literal _ (.real .nonneg) ⟨1, by decide⟩⟩⟩

/-- A probability program has unit density against its own law. -/
@[macro_inline] def ownDensity {program : context ⊢ Prob ty}
    (meaning : Meaning.Safe program Set.univ) :
    Exact.Encoded.ChurchDensityAnswer source environment result .prob program
      (((⟨meaning⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          program)).kernel.precomp
        encoding.encode encoding.measurable)
      encoding where
  exhibit := unitBeneath environment result
  holds := by
    refine law_view_of ⟨meaning⟩
      ⟨fun _ _ => ENNReal.finite ((Probability.Real.NNReal.ofRat 1
          (by decide))), ⟨ENNRealMeasurable.constant _ _, fun parameter => ?_⟩,
        fun _ _ => by simp only [ChurchValue.eval, unitBeneath, phrase_eval] <;> rfl⟩
    have one : ENNReal.finite ((Probability.Real.NNReal.ofRat 1
          (by decide))) = ENNReal.one := congrArg ENNReal.finite NNReal.ofRat_one
    change _ = _
    rw [one]
    change _ = Measure.withDensity _ (fun _ => ENNReal.one)
    rw [Measure.withDensity_one]

end Own

section Bootstrap

variable {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {shape : Shape} {argument : Ty} {encoding : Encoding source environment}

/-- The collapsed frame against a reference the draw has a density for: a step
that draws, runs a `vmap` of pixels open in the draw, and keeps the draw has
the draw's density times the frame's mass as its density against the same
reference. The goal determines the draw, the pixels and the reference, and
`derive` answers the draw's density. The obligations close by computation as
`pixelsMass`'s do. The exhibit runs the draw's density code and multiplies its
value by the product of per-pixel sums. -/
@[macro_inline, algorithm Rank.exactComputed] def collapsedPixels {prior : context ⊢ Prob ty}
    {values : (context, ty) ⊢ argument^shape}
    {coverage : Val ((.real .unitInterval) :: argument :: ty :: context) (.real .nonneg)}
    {likelihood : Val (.bool :: argument :: ty :: context) (.real .nonneg)}
    {reference : Kernel source result.space} (priorMeaning : Meaning.Safe prior Set.univ)
    (priorDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment result .prob prior reference
      encoding)
    (argumentType : FirstOrder argument := by first_order)
    (independent : coverage =
      (settled coverage).rename (Renaming.weaken (.real .unitInterval)) := by rfl)
    (valuesBuildable : Buildable values := by rfl)
    (coverageBuildable : Buildable coverage := by rfl)
    (likelihoodBuildable : Buildable likelihood := by rfl) (valuesPure : Pure values := by rfl)
    (coveragePure : Pure coverage := by rfl) (likelihoodPure : Pure likelihood := by rfl) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result .sfin
      (Code.collapse prior (Code.vmap values (pixelCode coverage likelihood))) reference encoding :=
  collapsed (priorGrade := .prob) (blockGrade := .sfin) priorMeaning
    (builtPixels (environment := FirstOrderContext.cons result environment) argumentType values
      coverage likelihood valuesBuildable coverageBuildable likelihoodBuildable).safe
    priorDensity
    (pixelsMass rfl argumentType independent valuesBuildable coverageBuildable likelihoodBuildable
      valuesPure coveragePure likelihoodPure)

/-- The collapsed frame against the draw's own law: `collapsedPixels` with the
unit density. The goal determines the draw and the pixels. `derive` answers
the draw's interpretation, and the exhibit runs the unit density and multiplies
it by the product of per-pixel sums. -/
@[macro_inline, algorithm Rank.exactOwnLaw] def collapsedFrame {prior : context ⊢ Prob ty}
    {values : (context, ty) ⊢ argument^shape}
    {coverage : Val ((.real .unitInterval) :: argument :: ty :: context) (.real .nonneg)}
    {likelihood : Val (.bool :: argument :: ty :: context) (.real .nonneg)}
    (meaning : Meaning.Safe prior Set.univ) (argumentType : FirstOrder argument := by first_order)
    (independent : coverage =
      (settled coverage).rename (Renaming.weaken (.real .unitInterval)) := by rfl)
    (valuesBuildable : Buildable values := by rfl)
    (coverageBuildable : Buildable coverage := by rfl)
    (likelihoodBuildable : Buildable likelihood := by rfl) (valuesPure : Pure values := by rfl)
    (coveragePure : Pure coverage := by rfl) (likelihoodPure : Pure likelihood := by rfl) :
    Exact.Encoded.ChurchDensityCodeAnswer source environment result .sfin
      (Code.collapse prior (Code.vmap values (pixelCode coverage likelihood)))
      (((⟨meaning⟩ : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          prior)).kernel.precomp
        encoding.encode encoding.measurable)
      encoding :=
  collapsedPixels meaning (Density.Code.densityCodeOfValue (ownDensity meaning))
    argumentType independent valuesBuildable coverageBuildable likelihoodBuildable valuesPure
    coveragePure likelihoodPure

end Bootstrap

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- Running a block and keeping the draw reweights the draw's QBS law by the
block's total mass, at arbitrary QBS `context`, `ty`, and `blockTy`. -/
@[trust_claim] theorem collapse_law {blockTy : Ty} {priorGrade blockGrade : Grade}
    {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (collapseSafe : Safe (Code.collapse prior block) Measure.Set.univ)
    (priorSafe : Safe prior Measure.Set.univ)
    (blockSafe : Safe block Measure.Set.univ)
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty)
        (meaning (Code.collapse prior block) collapseSafe input) =
      SFinite.weight
        (Hom.comp (SFinite.mass (space blockTy))
          (Hom.comp (Laws.embed blockGrade (space blockTy))
            (Hom.comp (meaning block blockSafe)
              (QuasiBorel.Space.pair (Hom.identity (space ty))
                (Hom.constant (space ty) (environment context) input)))))
        (Laws.embed priorGrade (space ty) (meaning prior priorSafe input)) := by
  let keepVal : Val (blockTy :: ty :: context) ty := .var (.tail .head)
  let innerSafe : Safe (.bind block (.ret keepVal)) Measure.Set.univ :=
    Safe.bind blockSafe (Safe.ret (Safe.var (.tail .head)))
  unfold Code.collapse
  erw [bind_embed_everywhere prior (.bind block (.ret keepVal)) collapseSafe priorSafe innerSafe input,
    SFinite.weight_apply]
  refine congrArg (SFinite.bind _) (Hom.ext fun sampled => ?_)
  change Laws.embed (Grade.join blockGrade .prob) (space ty)
      (meaning (.bind block (.ret keepVal)) innerSafe (sampled, input)) =
    SFinite.weightedPoint (space ty)
      (SFinite.mass (space blockTy)
        (Laws.embed blockGrade (space blockTy) (meaning block blockSafe (sampled, input))), sampled)
  erw [bind_embed_everywhere block (.ret keepVal) innerSafe blockSafe
      (Safe.ret (Safe.var (.tail .head))) (sampled, input)]
  have hConst :
      Hom.comp (Laws.embed .prob (space ty))
        (Hom.comp (meaning (.ret keepVal) (Safe.ret (Safe.var (.tail .head))))
          (QuasiBorel.Space.pair (Hom.identity (space blockTy))
            (Hom.constant (space blockTy) (environment (ty :: context)) (sampled, input)))) =
      Hom.constant (space blockTy) (SFinite.object (space ty)) (SFinite.pure (space ty) sampled) := by
    apply Hom.ext
    intro discarded
    change Laws.embed .prob (space ty)
        (meaning (.ret keepVal) (Safe.ret (Safe.var (.tail .head))) (discarded, sampled, input)) =
      SFinite.pure (space ty) sampled
    rw [Safe.Rules.ret_everywhere_of keepVal (Safe.ret (Safe.var (.tail .head)))
        (Safe.var (.tail .head)) (discarded, sampled, input),
      Safe.Values.var_apply (context := blockTy :: ty :: context) (.tail .head)
        (Safe.var (.tail .head)) (discarded, sampled, input),
      Ch.Meaning.Space.Laws.embed_unit]
    rfl
  erw [hConst]
  exact Step.bind_const_scale
    (Laws.embed blockGrade (space blockTy) (meaning block blockSafe (sampled, input)))
    (SFinite.pure (space ty) sampled)

/-- Exact collapsed-block density rule at arbitrary QBS encoding, result type,
and block type (scalar delivery). -/
@[macro_inline, trust_claim] def collapsedScalarAt {X : Core.Law.QSpace} {blockTy : Ty}
    {priorGrade blockGrade : Grade} {encode : Hom X (environment context)}
    {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (priorSafe : Safe prior Measure.Set.univ)
    (blockSafe : Safe block Measure.Set.univ)
    (priorDensity : Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) prior)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer
      (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode) block (fun _ => ENNReal.one)) :
    Core.Law.LawAnswer (Density.Law.densityAt encode ty reference) (Code.collapse prior block) where
  exhibit :=
    ⟨ch% priorDensity.exhibit.value * mass.exhibit.value,
      Bool.and_eq_true_iff.mpr ⟨priorDensity.exhibit.executable, mass.exhibit.executable⟩⟩
  holds := by
    obtain ⟨priorTarget, priorWitness, priorDen, priorSat, priorReal⟩ := priorDensity.holds
    let priorW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := priorWitness
    have hPriorDen : priorTarget = Hom.comp (Laws.embed priorGrade (space ty)) (meaning prior priorSafe) :=
      (Core.Law.churchLawSubject context priorGrade ty).functional priorDen
        (Core.Law.lawDenotation prior priorSafe)
    let massScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) := mass.exhibit
    let priorScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) := priorDensity.exhibit
    let collapseSafe : Safe (Code.collapse prior block) Measure.Set.univ :=
      Safe.bind priorSafe (Safe.bind blockSafe (Safe.ret (Safe.var (.tail .head))))
    let massW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp massScalar.eval (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (QuasiBorel.Space.pair priorW massW)
    let prodScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) :=
      ⟨.mul (d := .nonneg) (e := .nonneg) rfl priorScalar.value massScalar.value,
        Bool.and_eq_true_iff.mpr ⟨priorScalar.executable, massScalar.executable⟩⟩
    refine ⟨Hom.comp (Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty))
        (meaning (Code.collapse prior block) collapseSafe),
      witness, Core.Law.lawDenotation _ collapseSafe, fun x => ?_, fun x value => ?_⟩
    · change Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty)
          (meaning (Code.collapse prior block) collapseSafe (encode x)) = _
      rw [collapse_law collapseSafe priorSafe blockSafe (encode x)]
      have hPriorEq : Laws.embed priorGrade (space ty) (meaning prior priorSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight priorW x) (reference x) :=
        (congrArg (fun f => f (encode x)) hPriorDen).symm.trans (priorSat x)
      rw [hPriorEq, SFinite.weight_weight]
      refine congrArg (fun d => SFinite.weight d (reference x)) (Hom.ext fun y => ?_)
      change ENNReal.mul (priorW (y, x))
          (SFinite.mass (space blockTy)
            (Laws.embed blockGrade (space blockTy) (meaning block blockSafe (y, encode x)))) =
        ENNReal.mul (priorW (y, x)) (ENNReal.finite (massScalar.eval (y, encode x)))
      exact congrArg (ENNReal.mul (priorW (y, x))) (mass.mass blockSafe (y, x)).symm
    · change ENNReal.finite (meaning prodScalar.value prodScalar.safe (value, encode x)) =
        ENNReal.mul (priorW (value, x)) (ENNReal.finite (massScalar.eval (value, encode x)))
      rw [Safe.Values.binary_apply _ _ _ prodScalar.safe priorScalar.safe massScalar.safe]
      change ENNReal.finite (NNReal.mul (priorScalar.eval (value, encode x))
          (massScalar.eval (value, encode x))) = _
      rw [← ENNReal.finite_mul_finite, priorReal x value]

/-- Exact collapsed-block density rule at arbitrary QBS encoding, result type,
and block type (code delivery). -/
@[macro_inline, trust_claim] def collapsedAt {X : Core.Law.QSpace} {blockTy : Ty}
    {priorGrade blockGrade : Grade} {encode : Hom X (environment context)}
    {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (priorSafe : Safe prior Measure.Set.univ)
    (blockSafe : Safe block Measure.Set.univ)
    (priorDensity : Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference) prior)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer
      (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode) block (fun _ => ENNReal.one)) :
    Core.Law.LawAnswer (Density.Law.densityCodeAt encode ty reference)
      (Code.collapse prior block) where
  exhibit :=
    let factor := mass.exhibit.value
    ch% do
      let density ← priorDensity.exhibit
      return density * factor
  holds := by
    obtain ⟨priorTarget, priorWitness, priorDen, priorSat, priorCodeSafe, priorReal⟩ :=
      priorDensity.holds
    let priorW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace := priorWitness
    let massScalar : Exact.Law.Continuous.Law.Scalar (ty :: context) := mass.exhibit
    have hPriorDen : priorTarget = Hom.comp (Laws.embed priorGrade (space ty)) (meaning prior priorSafe) :=
      (Core.Law.churchLawSubject context priorGrade ty).functional priorDen
        (Core.Law.lawDenotation prior priorSafe)
    let collapseSafe : Safe (Code.collapse prior block) Measure.Set.univ :=
      Safe.bind priorSafe (Safe.bind blockSafe (Safe.ret (Safe.var (.tail .head))))
    let massWeakSafe : Safe (massScalar.value.weaken (.real .nonneg)) Measure.Set.univ :=
      Safe.rename massScalar.value (Renaming.weaken (.real .nonneg)) massScalar.safe
    let prodVal : Val (.real .nonneg :: ty :: context) (.real .nonneg) :=
      .mul (d := .nonneg) (e := .nonneg) rfl (.var .head)
        (massScalar.value.weaken (.real .nonneg))
    let prodValSafe : Safe prodVal Measure.Set.univ :=
      Safe.binary (.mul rfl) (Safe.var .head) massWeakSafe
    let exhibitSafe : Safe (.bind priorDensity.exhibit (.ret prodVal)) Measure.Set.univ :=
      Safe.bind priorCodeSafe (Safe.ret prodValSafe)
    let massW : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp massScalar.eval (QuasiBorel.Space.productMap (Hom.identity (space ty)) encode))
    let witness : Hom (QuasiBorel.Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (QuasiBorel.Space.pair priorW massW)
    refine ⟨Hom.comp (Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty))
        (meaning (Code.collapse prior block) collapseSafe),
      witness, Core.Law.lawDenotation _ collapseSafe, fun x => ?_, exhibitSafe, fun x value => ?_⟩
    · change Laws.embed (Grade.join priorGrade (Grade.join blockGrade .prob)) (space ty)
          (meaning (Code.collapse prior block) collapseSafe (encode x)) = _
      rw [collapse_law collapseSafe priorSafe blockSafe (encode x)]
      have hPriorEq : Laws.embed priorGrade (space ty) (meaning prior priorSafe (encode x)) =
          SFinite.weight (Density.Law.sectionWeight priorW x) (reference x) :=
        (congrArg (fun f => f (encode x)) hPriorDen).symm.trans (priorSat x)
      rw [hPriorEq, SFinite.weight_weight]
      refine congrArg (fun d => SFinite.weight d (reference x)) (Hom.ext fun y => ?_)
      change ENNReal.mul (priorW (y, x))
          (SFinite.mass (space blockTy)
            (Laws.embed blockGrade (space blockTy) (meaning block blockSafe (y, encode x)))) =
        ENNReal.mul (priorW (y, x)) (ENNReal.finite (massScalar.eval (y, encode x)))
      exact congrArg (ENNReal.mul (priorW (y, x))) (mass.mass blockSafe (y, x)).symm
    · obtain ⟨w, hLaw, hFin⟩ := priorReal x value
      refine ⟨NNReal.mul w (massScalar.eval (value, encode x)), ?_, ?_⟩
      · apply Laws.embed_injective .prob (space (.real .nonneg))
        erw [bind_embed_everywhere priorDensity.exhibit (.ret prodVal) exhibitSafe priorCodeSafe
            (Safe.ret prodValSafe) (value, encode x),
          hLaw, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
        change Laws.embed .prob (space (.real .nonneg))
            (meaning (.ret prodVal) (Safe.ret prodValSafe) (w, value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of prodVal (Safe.ret prodValSafe) prodValSafe
            (w, value, encode x),
          Safe.Values.binary_apply _ _ _ prodValSafe (Safe.var .head) massWeakSafe,
          Safe.Values.var_apply (context := .real .nonneg :: ty :: context) .head (Safe.var .head)
            (w, value, encode x),
          Safe.Meaning.weaken (bound := .real .nonneg) massScalar.value massScalar.safe
            massWeakSafe w (value, encode x)]
        rfl
      · rw [← ENNReal.finite_mul_finite, hFin]
        rfl

end LawQBS

end RePPL.Inference.Weighted.Estimators.Collapsed

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
