import RePPL.Ag.Templates.ExactBlock
import RePPL.Ag.Templates.Importance
import RePPL.Ag.Continuous.Presentation
import RePPL.Ag.Templates.Registry
import RePPL.Ag.Lanewise.Mass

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

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Probability Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag RePPL.Ag.Continuous

variable {α : Type} {source : Space α} {context : Ctx} {ty : Ty}

/-- Draw, run a block open in the draw, and keep the draw. -/
def Code.collapse {blockTy : Ty} {priorGrade blockGrade : Grade}
    (prior : Code context priorGrade ty) (block : Code (ty :: context) blockGrade blockTy) :
    Code context (Grade.join priorGrade (Grade.join blockGrade .prob)) ty :=
  .bind prior (.bind block (.ret (.var (.tail .head))))

/- A rule stated at the two binds matches a goal at `Code.collapse` through its
equation. -/
attribute [spelling] Code.collapse

/-- The collapsed program's interpretation. -/
noncomputable def collapseInterpretation {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (priorMeaning : Interpretation environment result prior)
    (blockMeaning : Interpretation (FirstOrderContext.cons result environment) blockType block) :
    Interpretation environment result (Code.collapse prior block) :=
  priorMeaning.bind (blockMeaning.bind
    (Interpretation.ret (.var (.tail .head)) (ValueMeasurable.var _ (.tail .head))))

/-- The collapsed program's first-order kernel is its draw's kernel reweighted
by the block's mass. It reads the program's own law, through the bind and
return readings, and names no interpreter witness. -/
@[trust_claim] theorem kernel_collapse_apply {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} (result : FirstOrder ty)
    (blockType : FirstOrder blockTy) {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    (meaning : HigherOrder.FirstOrderInterpretation environment result (Code.collapse prior block))
    (input : Env base context) :
    meaning.kernel input =
      ((⟨meaning.interpretable.1⟩ :
          HigherOrder.FirstOrderInterpretation environment result prior).kernel input).withDensity
        (fun sampled => (⟨meaning.interpretable.2.1⟩ : HigherOrder.FirstOrderInterpretation
          (FirstOrderContext.cons result environment) blockType block).kernel (sampled, input)
            Set.univ) := by
  refine (HigherOrder.FirstOrderInterpretation.kernel_bind_apply result meaning input).trans ?_
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.withDensity_apply _ _ setMeasurable,
    ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  rw [Kernel.precomp_apply]
  refine (HigherOrder.FirstOrderInterpretation.kernel_map_apply blockType
    (⟨meaning.interpretable.2⟩ : HigherOrder.FirstOrderInterpretation
      (FirstOrderContext.cons result environment) result
        (.bind block (.ret (.var (.tail .head))))) (sampled, input) setMeasurable).trans ?_
  have kept : ∀ point : blockTy.denote base,
      HigherOrder.toAtomic result ((HigherOrder.lookup (.tail .head)).toFun
        ((HigherOrder.ofAtomicEnvironmentHom
          (FirstOrderContext.cons blockType (FirstOrderContext.cons result environment))).toFun
          (point, (sampled, input)))) = sampled := fun point =>
    (congrArg (HigherOrder.toAtomic result) (HigherOrder.lookup_ofAtomicEnvironment
      (FirstOrderContext.cons blockType (FirstOrderContext.cons result environment))
      (.tail .head) (point, (sampled, input)))).trans (HigherOrder.toAtomic_ofAtomic result sampled)
  refine (lintegral_congr (right := fun _ => Measure.dirac result.space sampled set) _
    fun point => congrArg (fun value => Measure.dirac result.space value set) (kept point)).trans ?_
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
    (priorMeaning : Interpretation environment result prior)
    (blockMeaning : Interpretation (FirstOrderContext.cons result environment) blockType block)
    (input : Env base context) :
    ⟦collapseInterpretation priorMeaning blockMeaning⟧ input =
      (⟦priorMeaning⟧ input).withDensity (fun sampled => ⟦blockMeaning⟧ (sampled, input) Set.univ) := by
  have law := kernel_collapse_apply result blockType
    (HigherOrder.FirstOrderInterpretation.ofInterpretation
      (collapseInterpretation priorMeaning blockMeaning)) input
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation
      (collapseInterpretation priorMeaning blockMeaning),
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation priorMeaning,
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation blockMeaning] at law
  exact law

/-- The collapsed template. The draw's density against a reference and the
block's mass at every drawn value are the premises. The exhibit runs the
density's code and multiplies its value by the mass code, and the contract is
that the product is the program's density against the same reference. -/
def collapsed {blockTy : Ty} {priorGrade blockGrade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {blockType : FirstOrder blockTy} {prior : Code context priorGrade ty}
    {block : Code (ty :: context) blockGrade blockTy}
    {encoding : Encoding source environment}
    {reference : Kernel source result.space}
    (priorMeaning : Nonempty (Interpretation environment result prior))
    (blockMeaning : Nonempty (Interpretation (FirstOrderContext.cons result environment)
      blockType block))
    (priorDensity : Encoded.ChurchDensityCodeAnswer source environment result priorGrade
      prior reference encoding)
    (mass : Encoded.ChurchIntegralAnswer (Space.product source result.space)
      (FirstOrderContext.cons result environment) blockType blockGrade block (fun _ => ENNReal.one)
        (Encoding.extend result (inner := encoding))) :
    Encoded.ChurchDensityCodeAnswer source environment result
      (Grade.join priorGrade (Grade.join blockGrade .prob)) (Code.collapse prior block)
      reference encoding where
  exhibit := .bind priorDensity.exhibit
    (likelihoodBeneath (environment := environment) (result := result)
      (mass.exhibit : ChurchValue (FirstOrderContext.cons result environment) .nnreal).value
      (mass.exhibit : ChurchValue (FirstOrderContext.cons result environment) .nnreal).evidence.measurable).toCode
  ledger := priorDensity.ledger.append mass.ledger
  holds := by
    obtain ⟨priorMeaning⟩ := priorMeaning
    obtain ⟨blockMeaning⟩ := blockMeaning
    obtain ⟨priorWitness, ⟨priorMeasurable, priorIsDensity⟩, priorRealizes⟩ :=
      law_holds priorDensity priorMeaning
    obtain ⟨massWitness, massSatisfies, massRealizes⟩ := law_holds mass blockMeaning
    let delivered : ChurchValue (FirstOrderContext.cons result environment) .nnreal := mass.exhibit
    have massAt : ∀ parameter sampled,
        ⟦blockMeaning⟧ (sampled, encoding.encode parameter) Set.univ =
          conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode
            parameter
            sampled := by
      intro parameter sampled
      refine Eq.trans ?_ (massRealizes (parameter, sampled)).symm
      refine Eq.trans ?_ (massSatisfies (parameter, sampled))
      exact ((lintegral_const _ ENNReal.one).trans (ENNReal.one_mul _)).symm
    have realized := (conditionChainRealizer (environment := environment) (result := result)
      delivered.evidence.measurable
      (⟨priorDensity.exhibit, priorRealizes⟩ :
        Realizer (churchDensityCode environment result encoding.encode) priorWitness)).realization
    refine law_holds_of (collapseInterpretation priorMeaning blockMeaning)
      ⟨chainDensity
        (conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode)
        priorWitness, ⟨?_, fun parameter => ?_⟩, realized⟩
    · exact priorMeasurable.mul (ennreal_of_nnreal_measurable
        (MeasurableMap.comp delivered.evidence.measurable
          (stepInput_measurable result encoding.encode encoding.measurable)))
    · have priorAt := priorIsDensity parameter
      rw [Kernel.precomp_apply] at priorAt
      rw [Kernel.precomp_apply, collapse_apply, priorAt]
      have weightMeasurable : ENNRealMeasurable result.space
          (conditionDensity delivered.value (pure := delivered.evidence.pure) encoding.encode
            parameter) :=
        ennreal_of_nnreal_measurable (MeasurableMap.comp delivered.evidence.measurable
          (Space.pair_measurable (MeasurableMap.identity result.space)
            (MeasurableMap.constant result.space environment.space (encoding.encode parameter))))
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

open Problib.Measure.Real (uniform01 UnitInterval uniform01_isProbability uniform01_real_initial)

variable {environment : FirstOrderContext context}

/-- The draw a threshold is read at when it ignores the draw. -/
def zeroDraw : IntervalLiteral := ⟨⟨0, by decide⟩, by decide⟩

/-- The settled draw, as a point of the draw's carrier. -/
noncomputable def zeroPoint : Ty.unitInterval.denote base := base.intervalLiteral zeroDraw

/-- True when a Uniform draw falls below a nonnegative coverage. -/
def flipBelow (coverage : (context, 𝕀) ⊢ ℝ≥0) : context ⊢ Prob 𝔹 := ch% do
  let draw ← uniform
  return draw < coverage

/-- A pixel: draw the ownership, score it, and return it. -/
def pixelCode (coverage : (context, 𝕀) ⊢ ℝ≥0) (likelihood : (context, 𝔹) ⊢ ℝ≥0) :
    Code context .sfin .bool :=
  Code.condition (flipBelow coverage) likelihood

/-- The coverage read outside the draw. -/
@[implicit_reducible] def settled (coverage : (context, 𝕀) ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  coverage.subst (Substitution.single (.interval zeroDraw))

/-- The mass of ownership: the coverage, clamped at one. -/
@[implicit_reducible] def chanceTrue (coverage : context ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  ch% if 1 < coverage then 1 else coverage

/-- The mass of background: one minus the coverage, and zero above one. -/
@[implicit_reducible] def chanceFalse (coverage : context ⊢ ℝ≥0) : context ⊢ ℝ≥0 :=
  ch% if 1 < coverage then 0 else toNNReal (1 - coverage)

/-- The likelihood at a known ownership. -/
@[implicit_reducible] def likelihoodAt (likelihood : (context, 𝔹) ⊢ ℝ≥0) (owned : Bool) : context ⊢ ℝ≥0 :=
  likelihood.subst (Substitution.single (.bool owned))

/-- A pixel's mass: `c · L(true) + (1 − c) · L(false)`. -/
def pixelMass (coverage : (context, 𝕀) ⊢ ℝ≥0) (likelihood : (context, 𝔹) ⊢ ℝ≥0) :
    context ⊢ ℝ≥0 :=
  .nnrealAdd (.nnrealMul (chanceTrue (settled coverage)) (likelihoodAt likelihood true))
    (.nnrealMul (chanceFalse (settled coverage)) (likelihoodAt likelihood false))

private theorem flipReturn_pure (coverage : ChurchValue (FirstOrderContext.cons .unitInterval
    environment) .nnreal) :
    Pure (context := .unitInterval :: context)
      (.realLt (.intervalToReal (.var .head)) (.nnrealToReal coverage.value)) :=
  Bool.and_eq_true_iff.mpr ⟨rfl, coverage.evidence.pure⟩

private theorem flipReturn_measurable
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal) :
    ValueMeasurable (FirstOrderContext.cons .unitInterval environment) .bool
      (.realLt (.intervalToReal (.var .head)) (.nnrealToReal coverage.value))
      (flipReturn_pure (environment := environment) coverage) :=
  ValueMeasurable.realLt
    (ValueMeasurable.intervalToReal
      (ValueMeasurable.var (FirstOrderContext.cons .unitInterval environment) .head))
    (ValueMeasurable.nnrealToReal coverage.evidence.measurable)

noncomputable def flipInterpretation
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal) :
    Interpretation environment .bool (flipBelow coverage.value) :=
  (Interpretation.uniform environment).bind
    (Interpretation.ret _ (flipReturn_measurable (environment := environment) coverage))

open Classical in
/-- The flip's law at `true`: the settled coverage, clamped at one, when the
coverage ignores the draw. -/
theorem flip_true
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal)
    (still : ∀ draw input, coverage.eval (draw, input) = coverage.eval (zeroPoint, input))
    (input : Env base context) :
    ⟦flipInterpretation (environment := environment) coverage⟧ input (Set.singleton true) =
      if Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
          (Problib.Real.NNReal.toReal (coverage.eval (zeroPoint, input)))
        then ENNReal.one
        else ENNReal.finite (coverage.eval (zeroPoint, input)) := by
  let level := coverage.eval (zeroPoint, input)
  change ((Interpretation.uniform environment).bind
    (Interpretation.ret _ (flipReturn_measurable (environment := environment) coverage))).meaning.kernel
      input _ = _
  rw [Interpretation.bind_ret_apply]
  refine (Measure.map_apply _ _ _ (Space.discrete_measurable _)).trans ?_
  have same : Set.preimage (fun sampled : UnitInterval =>
      Phrase.eval base _ (flipReturn_pure (environment := environment) coverage) (sampled, input))
        (Set.singleton true) =
        fun sampled : UnitInterval =>
          Problib.Real.Construction.Dedekind.lt sampled.val (Problib.Real.NNReal.toReal level) := by
    apply Set.ext
    intro sampled
    change base.realLt sampled.val (base.nnrealToReal (coverage.eval (sampled, input))) = true ↔ _
    rw [still]
    simp [base, boolIndicator]
    rfl
  refine (congrArg (fun set => uniform01 set) same).trans ?_
  by_cases above : Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
      (Problib.Real.NNReal.toReal level)
  · rw [ite_eq_left above]
    have whole : (fun sampled : UnitInterval =>
        Problib.Real.Construction.Dedekind.lt sampled.val (Problib.Real.NNReal.toReal level)) =
          Set.univ :=
      Set.ext fun sampled => ⟨fun _ => True.intro, fun _ =>
        Problib.Real.Construction.Dedekind.lt_of_le_of_lt sampled.property.2 above⟩
    rw [whole]
    exact uniform01_isProbability.univ_eq_one
  · rw [ite_eq_right above]
    have atMostOne : Problib.Real.Construction.Dedekind.le (Problib.Real.NNReal.toReal level)
        Problib.Real.Construction.Dedekind.one := by
      rcases Problib.Real.Construction.Dedekind.le_total (Problib.Real.NNReal.toReal level)
          Problib.Real.Construction.Dedekind.one with below | over
      · exact below
      · exact Classical.byContradiction fun notBelow => above ⟨over, notBelow⟩
    exact (uniform01_real_initial _ atMostOne).trans (ENNReal.ofReal_toReal_finite level)

/-- The flip's two outcomes carry all of its mass. -/
private theorem flip_normalized
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal)
    (input : Env base context) :
    ENNReal.add (⟦flipInterpretation (environment := environment) coverage⟧ input (Set.singleton false))
      (⟦flipInterpretation (environment := environment) coverage⟧ input (Set.singleton true)) =
        ENNReal.one := by
  have probability : Measure.IsProbability
      (⟦flipInterpretation (environment := environment) coverage⟧ input) :=
    (flipInterpretation (environment := environment) coverage).probability input
  have split := lintegral_bool (⟦flipInterpretation (environment := environment) coverage⟧ input)
    (fun _ => ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, ENNReal.mul_one, ENNReal.mul_one] at split
  exact split.symm.trans probability.univ_eq_one

open Classical in
/-- The flip's law at `false`: one minus the settled coverage, and zero when
the coverage exceeds one. -/
theorem flip_false
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal)
    (still : ∀ draw input, coverage.eval (draw, input) = coverage.eval (zeroPoint, input))
    (input : Env base context) :
    ⟦flipInterpretation (environment := environment) coverage⟧ input (Set.singleton false) =
      if Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
          (Problib.Real.NNReal.toReal (coverage.eval (zeroPoint, input)))
        then ENNReal.zero
        else ENNReal.ofReal (Problib.Real.Construction.Dedekind.sub
          Problib.Real.Construction.Dedekind.one
          (Problib.Real.NNReal.toReal (coverage.eval (zeroPoint, input)))) := by
  let level := coverage.eval (zeroPoint, input)
  have onTrue := flip_true (environment := environment) coverage still input
  have total := flip_normalized (environment := environment) coverage input
  by_cases above : Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
      (Problib.Real.NNReal.toReal level)
  · rw [ite_eq_left above]
    rw [onTrue, ite_eq_left above] at total
    apply ENNReal.add_right_cancel_of_finite (factor := ENNReal.one)
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_finite Problib.Real.Construction.Dedekind.one)
    rw [total, ENNReal.zero_add]
  · rw [ite_eq_right above]
    rw [onTrue, ite_eq_right above] at total
    have atMostOne : Problib.Real.Construction.Dedekind.le (Problib.Real.NNReal.toReal level)
        Problib.Real.Construction.Dedekind.one := by
      rcases Problib.Real.Construction.Dedekind.le_total (Problib.Real.NNReal.toReal level)
          Problib.Real.Construction.Dedekind.one with below | over
      · exact below
      · exact Classical.byContradiction fun notBelow => above ⟨over, notBelow⟩
    apply ENNReal.add_right_cancel_of_finite (factor := ENNReal.finite level)
      (ENNReal.ofReal_toReal_finite level ▸
        ENNReal.ofReal_finite (Problib.Real.NNReal.toReal level))
    rw [total]
    calc ENNReal.one = ENNReal.ofReal Problib.Real.Construction.Dedekind.one :=
          ENNReal.ofReal_one.symm
      _ = ENNReal.ofReal (Problib.Real.Construction.Dedekind.add
            (Problib.Real.Construction.Dedekind.sub Problib.Real.Construction.Dedekind.one
              (Problib.Real.NNReal.toReal level)) (Problib.Real.NNReal.toReal level)) := by
          rw [Problib.Real.Construction.Dedekind.sub_add_cancel]
      _ = ENNReal.add (ENNReal.ofReal (Problib.Real.Construction.Dedekind.sub
            Problib.Real.Construction.Dedekind.one (Problib.Real.NNReal.toReal level)))
            (ENNReal.ofReal (Problib.Real.NNReal.toReal level)) :=
          ENNReal.ofReal_add (Problib.Real.Construction.Dedekind.sub_nonnegative atMostOne)
            level.property
      _ = _ := congrArg _ (ENNReal.ofReal_toReal_finite level)

private theorem congrArg2 {α β γ : Type} (function : α → β → γ) {left left' : α}
    {right right' : β} (first : left = left') (second : right = right') :
    function left right = function left' right' := by
  subst first second
  rfl

/-- A conditional value evaluates its selected arm. -/
private theorem eval_ite {outer : Ctx} {ty : Ty} (condition : outer ⊢ 𝔹)
    (left right : outer ⊢ ty) (pure : Pure (Val.ite condition left right))
    (input : Env base outer) :
    (Val.ite condition left right).eval base pure input =
      cond (condition.eval base (Pure.left pure) input)
        (left.eval base (Pure.left (Pure.right pure)) input)
        (right.eval base (Pure.right (Pure.right pure)) input) := by
  simp only [Phrase.eval]
  cases condition.eval base (Pure.left pure) input <;> rfl

/-- The coverage read at the settled draw. -/
theorem settled_eval (environment : FirstOrderContext context)
    (coverage : (context, 𝕀) ⊢ ℝ≥0) (coveragePure : Pure coverage)
    (pure : Pure (settled coverage)) (input : Env base context) :
    (settled coverage).eval base pure input =
      coverage.eval base coveragePure (zeroPoint, input) := by
  change (coverage.subst (Substitution.single (.interval zeroDraw))).eval base pure input = _
  rw [eval_subst_pure coveragePure _ (fun bound => by
    cases bound with
    | head => rfl
    | tail inner => exact (environment.lookup inner).total)]
  rw [Substitution.eval_single base _ rfl]
  rfl

/-- The likelihood read at a known ownership. -/
theorem likelihoodAt_eval (environment : FirstOrderContext context)
    (likelihood : (context, 𝔹) ⊢ ℝ≥0) (likelihoodPure : Pure likelihood)
    (owned : Bool) (pure : Pure (likelihoodAt likelihood owned)) (input : Env base context) :
    (likelihoodAt likelihood owned).eval base pure input =
      likelihood.eval base likelihoodPure (owned, input) := by
  change (likelihood.subst (Substitution.single (.bool owned))).eval base pure input = _
  rw [eval_subst_pure likelihoodPure _ (fun bound => by
    cases bound with
    | head => rfl
    | tail inner => exact (environment.lookup inner).total)]
  rw [Substitution.eval_single base _ rfl]
  rfl

open Classical in
theorem chanceTrue_eval (coverage : context ⊢ ℝ≥0) (pure : Pure (chanceTrue coverage))
    (coveragePure : Pure coverage) (input : Env base context) :
    ENNReal.finite ((chanceTrue coverage).eval base pure input) =
      if Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
          (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input))
        then ENNReal.one
        else ENNReal.finite (coverage.eval base coveragePure input) := by
  change ENNReal.finite ((Val.ite (.realLt (.real 1) (.nnrealToReal coverage)) (.nnrat 1)
    coverage).eval base pure input) = _
  rw [eval_ite]
  change ENNReal.finite (cond (Problib.Measure.boolIndicator
      (fun value => Problib.Real.Construction.Dedekind.lt value
        (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
      (base.realLiteral 1)) _ _) = _
  change ENNReal.finite (cond (Problib.Measure.boolIndicator
      (fun value => Problib.Real.Construction.Dedekind.lt value
        (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
      (Problib.Real.Construction.Dedekind.selection.ofRat 1)) _ _) = _
  rw [Problib.Real.Construction.Dedekind.ofRat_one]
  by_cases above : Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
      (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input))
  · have holds : Problib.Measure.boolIndicator (fun value => Problib.Real.Construction.Dedekind.lt
        value (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
        Problib.Real.Construction.Dedekind.one = true := decide_eq_true above
    rw [ite_eq_left above, holds]
    exact congrArg ENNReal.finite (Problib.Real.NNReal.ext
      (Problib.Real.Construction.Dedekind.ofRat_one))
  · have fails : Problib.Measure.boolIndicator (fun value => Problib.Real.Construction.Dedekind.lt
        value (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
        Problib.Real.Construction.Dedekind.one = false := decide_eq_false above
    rw [ite_eq_right above, fails]
    rfl

open Classical in
theorem chanceFalse_eval (coverage : context ⊢ ℝ≥0) (pure : Pure (chanceFalse coverage))
    (coveragePure : Pure coverage) (input : Env base context) :
    ENNReal.finite ((chanceFalse coverage).eval base pure input) =
      if Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
          (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input))
        then ENNReal.zero
        else ENNReal.ofReal (Problib.Real.Construction.Dedekind.sub
          Problib.Real.Construction.Dedekind.one
          (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input))) := by
  change ENNReal.finite ((Val.ite (.realLt (.real 1) (.nnrealToReal coverage)) (.nnrat 0)
    (.toNNReal (.realSub (.real 1) (.nnrealToReal coverage)))).eval base pure input) = _
  rw [eval_ite]
  change ENNReal.finite (cond (Problib.Measure.boolIndicator
      (fun value => Problib.Real.Construction.Dedekind.lt value
        (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
      (base.realLiteral 1)) _ _) = _
  change ENNReal.finite (cond (Problib.Measure.boolIndicator
      (fun value => Problib.Real.Construction.Dedekind.lt value
        (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
      (Problib.Real.Construction.Dedekind.selection.ofRat 1)) _ _) = _
  rw [Problib.Real.Construction.Dedekind.ofRat_one]
  by_cases above : Problib.Real.Construction.Dedekind.lt Problib.Real.Construction.Dedekind.one
      (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input))
  · have holds : Problib.Measure.boolIndicator (fun value => Problib.Real.Construction.Dedekind.lt
        value (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
        Problib.Real.Construction.Dedekind.one = true := decide_eq_true above
    rw [ite_eq_left above, holds]
    rfl
  · have fails : Problib.Measure.boolIndicator (fun value => Problib.Real.Construction.Dedekind.lt
        value (Problib.Real.NNReal.toReal (coverage.eval base coveragePure input)))
        Problib.Real.Construction.Dedekind.one = false := decide_eq_false above
    rw [ite_eq_right above, fails]
    rfl

/-- The pixel's interpretation: the flip, conditioned by the likelihood. -/
noncomputable def pixelInterpretation
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal)
    (likelihood : ChurchValue (FirstOrderContext.cons .bool environment) .nnreal) :
    Interpretation environment .bool (pixelCode coverage.value likelihood.value) :=
  (flipInterpretation (environment := environment) coverage).condition likelihood.value
    likelihood.evidence.measurable

open Classical in
/-- A pixel's mass is the delivered two-term sum, when its coverage ignores the
draw. -/
theorem pixel_mass
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval environment) .nnreal)
    (likelihood : ChurchValue (FirstOrderContext.cons .bool environment) .nnreal)
    (still : ∀ draw input, coverage.eval (draw, input) = coverage.eval (zeroPoint, input))
    (pure : Pure (pixelMass coverage.value likelihood.value)) (input : Env base context) :
    ⟦pixelInterpretation (environment := environment) coverage likelihood⟧ input Set.univ =
      ENNReal.finite ((pixelMass coverage.value likelihood.value).eval base pure input) := by
  have trueTerm : Pure (chanceTrue (settled coverage.value)) := Pure.left (Pure.left pure)
  have falseTerm : Pure (chanceFalse (settled coverage.value)) := Pure.left (Pure.right pure)
  have settledPure : Pure (settled coverage.value) := Pure.right (Pure.right trueTerm)
  have onTrue : Pure (likelihoodAt likelihood.value true) := Pure.right (Pure.left pure)
  have onFalse : Pure (likelihoodAt likelihood.value false) := Pure.right (Pure.right pure)
  symm
  change ENNReal.add
      (ENNReal.mul (ENNReal.finite ((chanceTrue (settled coverage.value)).eval base trueTerm input))
        (ENNReal.finite ((likelihoodAt likelihood.value true).eval base onTrue input)))
      (ENNReal.mul (ENNReal.finite ((chanceFalse (settled coverage.value)).eval base falseTerm input))
        (ENNReal.finite ((likelihoodAt likelihood.value false).eval base onFalse input))) = _
  rw [chanceTrue_eval _ trueTerm settledPure, chanceFalse_eval _ falseTerm settledPure,
    likelihoodAt_eval environment _ likelihood.evidence.pure,
    likelihoodAt_eval environment _ likelihood.evidence.pure,
    settled_eval environment _ coverage.evidence.pure]
  have law : ⟦pixelInterpretation (environment := environment) coverage likelihood⟧ input =
      (⟦flipInterpretation (environment := environment) coverage⟧ input).withDensity
        (fun sampled => ENNReal.finite (likelihood.value.eval base likelihood.evidence.pure
          (sampled, input))) :=
    Interpretation.condition_apply _ _ likelihood.evidence.measurable input
  rw [law]
  symm
  refine (Measure.withDensity_apply _ _ (Space.discrete_measurable _)).trans ?_
  refine (congrArg (fun measure => lintegral measure _) (Measure.restrict_univ _)).trans ?_
  refine (lintegral_bool _ _).trans ?_
  refine (congrArg2 (fun onFalse onTrue => ENNReal.add (ENNReal.mul onFalse _)
    (ENNReal.mul onTrue _)) (flip_false (environment := environment) coverage still input)
    (flip_true (environment := environment) coverage still input)).trans ?_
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
def pixelsMassValue (values : context ⊢ argument^shape) (coverage : Val (.unitInterval :: argument :: context) .nnreal)
    (likelihood : Val (.bool :: argument :: context) .nnreal) : context ⊢ ℝ≥0 :=
  Lanewise.vmapMassValue values (pixelMass coverage likelihood)

private theorem eval_congr {outer : Ctx} {ty : Ty} {left right : outer ⊢ ty} (equal : left = right)
    (leftPure : Pure left) (rightPure : Pure right) (input : Env base outer) :
    left.eval base leftPure input = right.eval base rightPure input := by
  subst equal
  rfl

/-- A coverage that is its settled reading, weakened past the draw, ignores the
draw. -/
theorem still_of_independent {outer : Ctx} {outerEnvironment : FirstOrderContext outer}
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval outerEnvironment) .nnreal)
    (independent : coverage.value = (settled coverage.value).rename (Renaming.weaken .unitInterval))
    (draw : Ty.unitInterval.denote base) (input : Env base outer) :
    coverage.eval (draw, input) = coverage.eval (zeroPoint, input) := by
  have renamedPure : Pure ((settled coverage.value).rename (Renaming.weaken .unitInterval)) :=
    independent ▸ coverage.evidence.pure
  have settledPure : Pure (settled coverage.value) :=
    ((settled coverage.value).admitted_rename _).symm.trans renamedPure
  have read : ∀ point, coverage.eval (point, input) =
      (settled coverage.value).eval base settledPure input := fun point => by
    refine (eval_congr independent coverage.evidence.pure renamedPure (point, input)).trans ?_
    have renamed := congrFun (Phrase.eval_rename base (settled coverage.value)
      (Renaming.weaken .unitInterval) renamedPure) (point, input)
    simp only [JDen.comap, Renaming.eval_weaken] at renamed
    exact renamed
  exact (read draw).trans (read zeroPoint).symm

/-- The pixels' interpretation: one pixel per entry of the tensor. -/
noncomputable def pixelsInterpretation (argumentType : FirstOrder argument)
    (values : ChurchValue environment (.tensor shape argumentType))
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval
      (FirstOrderContext.cons argumentType environment)) .nnreal)
    (likelihood : ChurchValue (FirstOrderContext.cons .bool
      (FirstOrderContext.cons argumentType environment)) .nnreal) :
    Interpretation environment (.tensor shape .bool)
      (Code.vmap values.value (pixelCode coverage.value likelihood.value)) :=
  ⟨Meaning.vmap argumentType values.value values.evidence.measurable
      (pixelInterpretation (environment := FirstOrderContext.cons argumentType environment)
        coverage likelihood).meaning,
    Derivation.vmap argumentType values.evidence.measurable
      (pixelInterpretation (environment := FirstOrderContext.cons argumentType environment)
        coverage likelihood).derivation⟩

/-- The pixels' mass is the delivered product of two-term sums. -/
theorem pixels_mass (argumentType : FirstOrder argument)
    (values : ChurchValue environment (.tensor shape argumentType))
    (coverage : ChurchValue (FirstOrderContext.cons .unitInterval
      (FirstOrderContext.cons argumentType environment)) .nnreal)
    (likelihood : ChurchValue (FirstOrderContext.cons .bool
      (FirstOrderContext.cons argumentType environment)) .nnreal)
    (independent : coverage.value = (settled coverage.value).rename (Renaming.weaken .unitInterval))
    (pixelPure : Pure (pixelMass coverage.value likelihood.value))
    (pure : Pure (pixelsMassValue values.value coverage.value likelihood.value))
    (input : Env base context) :
    ENNReal.finite ((pixelsMassValue values.value coverage.value likelihood.value).eval base pure input) =
      ⟦pixelsInterpretation argumentType values coverage likelihood⟧ input Set.univ :=
  Lanewise.vmapMassValue_mass argumentType values.evidence.measurable
    (pixelInterpretation (environment := FirstOrderContext.cons argumentType environment) coverage
      likelihood).meaning pixelPure pure input fun _ =>
    pixel_mass (environment := FirstOrderContext.cons argumentType environment) coverage likelihood
      (still_of_independent (outerEnvironment := FirstOrderContext.cons argumentType environment)
        coverage independent) pixelPure _

/-- The values' evidence, rebuilt from their syntax. -/
noncomputable def builtValue {outer : Ctx} {ty : Ty} {outerEnvironment : FirstOrderContext outer}
    (result : FirstOrder ty) (value : outer ⊢ ty) (buildable : Buildable value) :
    ChurchValue outerEnvironment result :=
  ⟨value, (ValueEvidence.build? _ _ value).reconstruct (buildablePremise value buildable _ _)⟩

/-- The pixels' interpretation, from buildable values. -/
noncomputable def builtPixels (argumentType : FirstOrder argument)
    (values : context ⊢ argument^shape)
    (coverage : Val (.unitInterval :: argument :: context) .nnreal)
    (likelihood : Val (.bool :: argument :: context) .nnreal)
    (valuesBuildable : Buildable values) (coverageBuildable : Buildable coverage)
    (likelihoodBuildable : Buildable likelihood) :
    Interpretation environment (.tensor shape .bool)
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
    {coverage : Val (.unitInterval :: argument :: context) .nnreal}
    {likelihood : Val (.bool :: argument :: context) .nnreal}
    (coveragePure : Pure coverage) (likelihoodPure : Pure likelihood) :
    Pure (pixelMass coverage likelihood) := by
  have outer := FirstOrderContext.cons argumentType contextEnvironment
  have settledPure : Pure (settled coverage) := subst_pure coveragePure _ (single_pure outer rfl)
  have truePure : Pure (likelihoodAt likelihood true) :=
    subst_pure likelihoodPure _ (single_pure outer rfl)
  have falsePure : Pure (likelihoodAt likelihood false) :=
    subst_pure likelihoodPure _ (single_pure outer rfl)
  simp only [Ch.Pure] at settledPure truePure falsePure ⊢
  simp only [pixelMass, chanceTrue, chanceFalse, Phrase.admitted, settledPure, truePure,
    falsePure, Bool.and_self]

/-- The pixels' mass is pure when the values and a pixel's mass are. -/
theorem pixelsMassValue_pure (contextEnvironment : FirstOrderContext context)
    {values : context ⊢ argument^shape}
    {coverage : Val (.unitInterval :: argument :: context) .nnreal}
    {likelihood : Val (.bool :: argument :: context) .nnreal}
    (valuesPure : Pure values) (pixelPure : Pure (pixelMass coverage likelihood)) :
    Pure (pixelsMassValue values coverage likelihood) :=
  Lanewise.vmapMassValue_pure contextEnvironment valuesPure pixelPure

/-- The pixels' mass as delivered Church value, with its evidence. -/
def pixelsMassChurch (argumentType : FirstOrder argument)
    (values : context ⊢ argument^shape)
    (coverage : Val (.unitInterval :: argument :: context) .nnreal)
    (likelihood : Val (.bool :: argument :: context) .nnreal)
    (independent : coverage = (settled coverage).rename (Renaming.weaken .unitInterval))
    (valuesBuildable : Buildable values) (coverageBuildable : Buildable coverage)
    (likelihoodBuildable : Buildable likelihood)
    (pixelPure : Pure (pixelMass coverage likelihood))
    (pure : Pure (pixelsMassValue values coverage likelihood)) :
    ChurchValue environment .nnreal where
  value := pixelsMassValue values coverage likelihood
  evidence := ⟨pure, by
    apply Problib.Inference.weight_measurable_of_finite
    rw [show (fun input => ENNReal.finite
        ((pixelsMassValue values coverage likelihood).eval base pure input)) =
        fun input => ⟦builtPixels (environment := environment) argumentType values coverage
          likelihood valuesBuildable coverageBuildable likelihoodBuildable⟧ input Set.univ from
      funext (pixels_mass argumentType (builtValue _ values valuesBuildable)
        (builtValue _ coverage coverageBuildable) (builtValue _ likelihood likelihoodBuildable)
        independent pixelPure pure)]
    exact (builtPixels argumentType values coverage likelihood valuesBuildable coverageBuildable
      likelihoodBuildable).meaning.kernel.measurable (Space.univ _)⟩

/-- A block of pixels, one per entry of a tensor, answered with its mass as a
Church product of two-term sums. The obligations close by computation: the
block is a `vmap` of pixels, the coverage ignores the draw, and the values are
buildable. -/
def pixelsMass {α : Type} {parameters : Space α} {encoding : Encoding parameters environment}
    {block : Code context .sfin (.tensor shape .bool)}
    {values : context ⊢ argument^shape}
    {coverage : Val (.unitInterval :: argument :: context) .nnreal}
    {likelihood : Val (.bool :: argument :: context) .nnreal}
    (shaped : block = Code.vmap values (pixelCode coverage likelihood) := by rfl)
    (argumentType : FirstOrder argument := by first_order)
    (independent : coverage = (settled coverage).rename (Renaming.weaken .unitInterval) := by rfl)
    (valuesBuildable : Buildable values := by rfl)
    (coverageBuildable : Buildable coverage := by rfl)
    (likelihoodBuildable : Buildable likelihood := by rfl)
    (valuesPure : Pure values := by rfl) (coveragePure : Pure coverage := by rfl)
    (likelihoodPure : Pure likelihood := by rfl) :
    Encoded.ChurchIntegralAnswer parameters environment (.tensor shape .bool) .sfin
      block (fun _ => ENNReal.one) encoding where
  exhibit := pixelsMassChurch argumentType values coverage likelihood independent valuesBuildable
    coverageBuildable likelihoodBuildable
    (pixelMass_pure environment argumentType coveragePure likelihoodPure)
    (pixelsMassValue_pure environment valuesPure
      (pixelMass_pure environment argumentType coveragePure likelihoodPure))
  ledger := .nil
  holds := by
    have pixelPure := pixelMass_pure environment argumentType coveragePure likelihoodPure
    have pure := pixelsMassValue_pure environment valuesPure pixelPure
    subst shaped
    let interpretation := builtPixels (environment := environment) argumentType values coverage
      likelihood valuesBuildable coverageBuildable likelihoodBuildable
    refine law_holds_of interpretation
      ⟨fun parameter => lintegral (⟦interpretation⟧ (encoding.encode parameter)) (fun _ =>
        ENNReal.one), fun _ => rfl, fun parameter => ?_⟩
    show ENNReal.finite ((pixelsMassValue values coverage likelihood).eval base pure
      (encoding.encode parameter)) = lintegral (⟦interpretation⟧ (encoding.encode parameter))
        (fun _ => ENNReal.one)
    refine (pixels_mass (environment := environment) argumentType (builtValue _ values valuesBuildable)
        (builtValue _ coverage coverageBuildable) (builtValue _ likelihood likelihoodBuildable)
        independent pixelPure pure (encoding.encode parameter)).trans ?_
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
    ChurchValue (FirstOrderContext.cons result environment) .nnreal :=
  ⟨.nnrat 1, ⟨rfl, ValueMeasurable.nnrat _ 1⟩⟩

/-- A probability program has unit density against its own law. -/
@[macro_inline] def ownDensity {program : context ⊢ Prob ty}
    (meaning : Nonempty (Interpretation environment result program)) :
    Encoded.ChurchDensityAnswer source environment result .prob program
      (⟦chosen meaning⟧.precomp encoding.encode encoding.measurable) encoding where
  exhibit := unitBeneath environment result
  ledger := .nil
  holds := by
    refine law_holds_of (chosen meaning) ⟨fun _ _ => ENNReal.finite (base.nnrealLiteral 1),
      ⟨ENNRealMeasurable.constant _ _, fun parameter => ?_⟩,
      fun _ _ => by simp only [ChurchValue.eval, unitBeneath, Phrase.eval]⟩
    have one : ENNReal.finite (base.nnrealLiteral 1) = ENNReal.one :=
      congrArg ENNReal.finite NNReal.ofRat_one
    change _ = _
    rw [one]
    change _ = Measure.withDensity _ (fun _ => ENNReal.one)
    rw [Measure.withDensity_one]

end Own

section Bootstrap

variable {environment : FirstOrderContext context} {result : FirstOrder ty}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {shape : Shape} {argument : Ty}
  {encoding : Encoding source environment}

/-- The collapsed frame against a reference the draw has a density for: a step
that draws, runs a `vmap` of pixels open in the draw, and keeps the draw has
the draw's density times the frame's mass as its density against the same
reference. The goal determines the draw, the pixels and the reference, and
`derive` answers the draw's density. The obligations close by computation as
`pixelsMass`'s do. The exhibit runs the draw's density code and multiplies its
value by the product of per-pixel sums. -/
@[macro_inline, template Rank.exactComputed] def collapsedPixels {prior : context ⊢ Prob ty}
    {values : (context, ty) ⊢ argument^shape}
    {coverage : Val (.unitInterval :: argument :: ty :: context) .nnreal}
    {likelihood : Val (.bool :: argument :: ty :: context) .nnreal}
    {reference : Kernel source result.space}
    (priorMeaning : Nonempty (Interpretation environment result prior))
    (priorDensity : Encoded.ChurchDensityCodeAnswer source environment result .prob
      prior reference encoding)
    (argumentType : FirstOrder argument := by first_order)
    (independent : coverage = (settled coverage).rename (Renaming.weaken .unitInterval) := by rfl)
    (valuesBuildable : Buildable values := by rfl)
    (coverageBuildable : Buildable coverage := by rfl)
    (likelihoodBuildable : Buildable likelihood := by rfl)
    (valuesPure : Pure values := by rfl) (coveragePure : Pure coverage := by rfl)
    (likelihoodPure : Pure likelihood := by rfl) :
    Encoded.ChurchDensityCodeAnswer source environment result .sfin
      (Code.collapse prior (Code.vmap values (pixelCode coverage likelihood))) reference encoding :=
  collapsed (priorGrade := .prob) (blockGrade := .sfin) priorMeaning
    ⟨builtPixels (environment := FirstOrderContext.cons result environment) argumentType values
      coverage likelihood valuesBuildable coverageBuildable likelihoodBuildable⟩ priorDensity
    (pixelsMass rfl argumentType independent valuesBuildable coverageBuildable likelihoodBuildable
      valuesPure coveragePure likelihoodPure)

/-- The collapsed frame against the draw's own law: `collapsedPixels` with the
unit density. The goal determines the draw and the pixels. `derive` answers
the draw's interpretation, and the exhibit runs the unit density and multiplies
it by the product of per-pixel sums. -/
@[macro_inline, template Rank.exactOwnLaw] def collapsedFrame {prior : context ⊢ Prob ty}
    {values : (context, ty) ⊢ argument^shape}
    {coverage : Val (.unitInterval :: argument :: ty :: context) .nnreal}
    {likelihood : Val (.bool :: argument :: ty :: context) .nnreal}
    (meaning : Nonempty (Interpretation environment result prior))
    (argumentType : FirstOrder argument := by first_order)
    (independent : coverage = (settled coverage).rename (Renaming.weaken .unitInterval) := by rfl)
    (valuesBuildable : Buildable values := by rfl)
    (coverageBuildable : Buildable coverage := by rfl)
    (likelihoodBuildable : Buildable likelihood := by rfl)
    (valuesPure : Pure values := by rfl) (coveragePure : Pure coverage := by rfl)
    (likelihoodPure : Pure likelihood := by rfl) :
    Encoded.ChurchDensityCodeAnswer source environment result .sfin
      (Code.collapse prior (Code.vmap values (pixelCode coverage likelihood)))
      (⟦chosen meaning⟧.precomp encoding.encode encoding.measurable) encoding :=
  collapsedPixels meaning (densityCodeOfValue (ownDensity meaning)) argumentType independent
    valuesBuildable coverageBuildable likelihoodBuildable valuesPure coveragePure likelihoodPure

end Bootstrap

end RePPL.Ag.Templates
