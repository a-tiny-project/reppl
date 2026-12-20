module
public import RePPL.Inference.Weighted.Law
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Ch.Meaning.Rewrite.Spine
public import RePPL.Inference.Weighted.Estimators.Estimate
public import RePPL.Inference.Weighted.Compose
public import Probability.Inference.Sequential
meta import Trust.Claim

@[expose] public section

/-! SMC steps: one weighted draw from a reciprocal draw and a numerator estimate.

An SMC step draws an auxiliary value `u` with a weight `r`, reads a numerator
estimate `e` at `u`, and returns a transformed value at `u` with weight
`r · e` (`smcStepCode`). The numerator and the transform read `u` through a
returned projection of the drawn pair, so neither reads `r`. Probability's
`smcStepKernel` is the SMC step's kernel (`smcStepCode_kernel_reading`), and
`barycenterKernel_smcStep` computes its barycenter: the draw's barycenter,
weighted by the numerator's mean and pushed through the transform
(`smcStepCode_reading_apply`).

An SMC step's facts (`SMCStepFacts`, `LaneSMCStepFacts`) are its parts'
interpretations, a mean the numerator is unbiased for, and the SMC step equation.
They give a properly weighted sampler (`smcStepSampler`), `propagate`'s law
(`smcStepCode_law`) and a move's (`smcStepLane_law`), each at any program with a
reading of the SMC step's kernel at every first-order reading of the SMC step
(`KernelRefines`). The instances keep their programs through one
refinement each, stated on regions and read at first-order readings through
`LawRefines.kernelRefines`:

* `importance_lawRefines`: importance is the SMC step at a sampler's unit-weight
  draws, with the density estimate as numerator;
* `propagate_lawRefines`: `propagate` is the SMC step at numerator one;
* `rejuvenate_lawRefines`: `rejuvenate`'s lane is the reweighted SMC step at an
  invariant move's unit-weight draws.

The refinements reassociate a unit-weight draw (`bind_assoc_lawRefines`)
and drop a returned head (`bind_return_lawRefines`).
-/
open Probability.Measure.Real (nonnegativeBorel)

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.Step

open Probability.Measure Probability.Real
open Probability.Inference
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Rewrite.Spine
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-! ### The former -/
section Former

variable {context : Ctx} {aux next : Ty}

/-- An SMC step: draw `(u, r)`, read the numerator estimate `e` at `u`, and return
the transform at `u` with weight `r · e`. -/
@[trust_claim] def smcStepCode (draw : context ⊢ Prob (Ty.product aux (.real .nonneg)))
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) :
    context ⊢ Prob (Ty.product next (.real .nonneg)) :=
  let numeratorAt :=
    numerator.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))
  let transformed :=
    (transform.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
      (.real .nonneg)
  ch% do
    let weighted ← draw
    let point := weighted.1
    let weight ← numeratorAt
    return (transformed, weighted.2 * weight)

variable {environment : FirstOrderContext context} {auxType : FirstOrder aux}
  {nextType : FirstOrder next}

/-- A pair of an environment and an auxiliary value, read as the context the
auxiliary value extends. -/
@[trust_claim] abbrev smcStepSwap (context : Ctx) (aux : Ty) :
    Env base context × aux.denote base → Env base (aux :: context) :=
  fun point => (point.2, point.1)

/-- A context's head, moved to the right of the pair. -/
@[trust_claim] theorem smcStep_swap_measurable (environment : FirstOrderContext context)
    (auxType : FirstOrder aux) :
    MeasurableMap (Space.product environment.space auxType.space)
      (FirstOrderContext.cons auxType environment).space (smcStepSwap context aux) :=
  Space.pair_measurable (Space.second_measurable _ _) (Space.first_measurable _ _)

/-- The SMC step is first-order when its draw and its numerator are. Its returns
read pure values. -/
@[trust_claim] theorem smcStepCodeFirstOrder (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))} {numerator : (context, aux) ⊢ Prob ℝ≥0}
    {transform : (context, aux) ⊢ next} {pure : Pure transform}
    (drawReading : FirstOrderInterpretation environment (.product auxType (.real .nonneg)) draw)
    (numeratorReading : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) numerator)
    (transformMeasurable : ValueMeasurable (FirstOrderContext.cons auxType environment) nextType
      transform pure) :
    FirstOrderInterpretation environment (.product nextType (.real .nonneg))
      (smcStepCode draw numerator transform) :=
  let drawn := FirstOrderContext.cons (.product auxType (.real .nonneg)) environment
  let read := FirstOrderContext.cons auxType drawn
  let estimated := FirstOrderContext.cons (.real .nonneg) read
  let projected : ValueEvidence drawn auxType (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := auxType) (rightType := (.real .nonneg))
        (ValueMeasurable.var drawn .head)⟩
  let weighted : ValueEvidence estimated (.product nextType (.real .nonneg))
      (.pair
        ((transform.rename
            (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
          (.real .nonneg))
        (.mul rfl (.snd (.var (.tail (.tail .head)))) (.var .head))) :=
    ⟨_,
      ValueMeasurable.pair
        (ValueMeasurable.rename
          (ValueMeasurable.rename transformMeasurable read (Renaming.lift (Renaming.weaken _)))
          estimated (Renaming.weaken (.real .nonneg)))
        (ValueMeasurable.binary (resultType := .real .nonneg) (.mul rfl)
          (ValueMeasurable.snd (leftType := auxType) (rightType := (.real .nonneg))
            (ValueMeasurable.var estimated (.tail (.tail .head))))
          (ValueMeasurable.var estimated .head))⟩
  drawReading.bind (FirstOrderInterpretation.bind (a := auxType)
    (FirstOrderInterpretation.ret projected.pure)
    ((numeratorReading.rename (Renaming.lift (Renaming.weaken _)) read).bind
      (FirstOrderInterpretation.ret weighted.pure)))

/-- The SMC step's kernel, at any first-order reading of it, of its draw and of
its numerator, is Probability's `smcStepKernel` of the draw's kernel, the numerator's
and the transform. -/
@[trust_claim] theorem smcStepCode_kernel_reading (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))} {numerator : (context, aux) ⊢ Prob ℝ≥0}
    {transform : (context, aux) ⊢ next} {pure : Pure transform}
    (reading : FirstOrderInterpretation environment (.product nextType (.real .nonneg))
      (smcStepCode draw numerator transform))
    (drawReading : FirstOrderInterpretation environment (.product auxType (.real .nonneg)) draw)
    (numeratorReading : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) numerator)
    (transformMeasurable : ValueMeasurable (FirstOrderContext.cons auxType environment) nextType
      transform pure) :
    reading.kernel =
      smcStepKernel (drawReading.kernel) (drawReading.kernel_isSFinite)
        ((numeratorReading.kernel).precomp (smcStepSwap context aux)
          (smcStep_swap_measurable environment auxType))
        ((numeratorReading.kernel_isSFinite).precomp (smcStepSwap context aux)
          (smcStep_swap_measurable environment auxType))
        (fun point => transform.eval base pure (smcStepSwap context aux point))
        (MeasurableMap.comp transformMeasurable (smcStep_swap_measurable environment auxType)) := by
  let drawn := FirstOrderContext.cons (.product auxType (.real .nonneg)) environment
  let read := FirstOrderContext.cons auxType drawn
  let estimated := FirstOrderContext.cons (.real .nonneg) read
  have projectedEvidence : ValueEvidence drawn auxType (.fst (.var .head)) :=
    ⟨_,
      ValueMeasurable.fst (leftType := auxType) (rightType := (.real .nonneg))
        (ValueMeasurable.var drawn .head)⟩
  have projected : FirstOrderInterpretation drawn auxType (.ret (.fst (.var .head))) :=
    FirstOrderInterpretation.ret projectedEvidence.pure
  have numeratorRenamed : FirstOrderInterpretation read (.real .nonneg)
      (numerator.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))) :=
    numeratorReading.rename _ read
  have weighted : ValueEvidence estimated (.product nextType (.real .nonneg))
      (.pair
        ((transform.rename
            (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
          (.real .nonneg))
        (.mul rfl (.snd (.var (.tail (.tail .head)))) (.var .head))) :=
    ⟨_,
      ValueMeasurable.pair
        (ValueMeasurable.rename
          (ValueMeasurable.rename transformMeasurable read (Renaming.lift (Renaming.weaken _)))
          estimated (Renaming.weaken (.real .nonneg)))
        (ValueMeasurable.binary (resultType := .real .nonneg) (.mul rfl)
          (ValueMeasurable.snd (leftType := auxType) (rightType := (.real .nonneg))
            (ValueMeasurable.var estimated (.tail (.tail .head))))
          (ValueMeasurable.var estimated .head))⟩
  have returned : FirstOrderInterpretation estimated (.product nextType (.real .nonneg))
      (.ret (.pair
        ((transform.rename
            (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
          (.real .nonneg))
        (.mul rfl (.snd (.var (.tail (.tail .head)))) (.var .head)))) :=
    FirstOrderInterpretation.ret weighted.pure
  have estimate := numeratorRenamed.bind returned
  have afterDraw := projected.bind estimate
  apply Kernel.ext
  intro input
  refine (FirstOrderInterpretation.kernel_bind drawReading afterDraw input).trans ?_
  rw [smcStepKernel, Kernel.comp_apply, Kernel.attach_apply, Measure.bind_map]
  apply congrArg (fun kernel => (drawReading.kernel input).bind kernel)
  apply Kernel.ext
  intro drawnValue
  rw [Kernel.precomp_apply]
  rw [FirstOrderInterpretation.kernel_bind_point auxType afterDraw projected estimate
      (FirstOrderInterpretation.kernel_ret_eval projectedEvidence.pure projected _),
    FirstOrderInterpretation.kernel_bind numeratorRenamed returned]
  simp only [Kernel.precomp_apply]
  have resultMeasurable : MeasurableMap
      (Space.product
        (Space.product environment.space (Space.product auxType.space nonnegativeBorel))
        nonnegativeBorel)
      (Space.product nextType.space nonnegativeBorel) (fun draw =>
        (transform.eval base pure (smcStepSwap context aux (draw.1.1, draw.1.2.1)),
          NNReal.mul draw.1.2.2 draw.2)) :=
    smcStep_result_measurable
      (MeasurableMap.comp transformMeasurable (smcStep_swap_measurable environment auxType))
  conv =>
    rhs
    rw [Kernel.map_apply _ _ resultMeasurable, Kernel.attach_apply,
      Kernel.precomp_apply, Kernel.precomp_apply,
      Measure.map_comp _ _ _ _ resultMeasurable]
  have read : Phrase.eval base (Val.var Var.head).fst projectedEvidence.pure (drawnValue, input) =
      drawnValue.fst := by simp only [phrase_eval, Var.get]
  rw [FirstOrderInterpretation.kernel_rename_apply numeratorRenamed numeratorReading,
    Renaming.eval_lift, Renaming.eval_weaken]
  conv => lhs; arg 1; rw [read]
  conv => rhs; rw [← Measure.bind_deterministic]
  apply congrArg (fun kernel => (numeratorReading.kernel (drawnValue.1, input)).bind kernel)
  apply Kernel.ext
  intro weight
  change (returned.kernel
    (weight, Phrase.eval base (Val.var Var.head).fst projectedEvidence.pure (drawnValue, input),
      drawnValue, input)) = _
  rw [read, FirstOrderInterpretation.kernel_ret_eval weighted.pure returned]
  rw [Kernel.deterministic_apply]
  apply congrArg (Measure.dirac _)
  simp only [phrase_eval, Var.get]
  apply Prod.ext
  · change ((transform.rename _).rename _).eval base _ _ = _
    rw [Phrase.eval_rename, Phrase.eval_rename]
    simp only [JDen.comap, Renaming.eval_weaken, Renaming.eval_lift, smcStepSwap]
  · rfl

/-- A first-order numerator's mean is an unbiased estimate's: its own
integral. -/
@[trust_claim] theorem smcStep_numerator_unbiased_reading (auxType : FirstOrder aux)
    {numerator : (context, aux) ⊢ Prob ℝ≥0}
    (numeratorReading : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) numerator) :
    UnbiasedEstimate
      (fun point =>
        lintegral (numeratorReading.kernel (smcStepSwap context aux point))
          (fun weight => ENNReal.finite (weight)))
      ((numeratorReading.kernel).precomp (smcStepSwap context aux)
        (smcStep_swap_measurable environment auxType)) where
  probability := fun point => (numeratorReading.kernel_isProbability (point.2, point.1))
  mean_eq := fun point => by rfl

/-- The SMC step's barycenter at an input, at any first-order reading of it, of
its draw and of its numerator, is the draw's, weighted by the numerator's mean
at each auxiliary value and pushed through the transform. -/
@[trust_claim] theorem smcStepCode_reading_apply (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))} {numerator : (context, aux) ⊢ Prob ℝ≥0}
    {transform : (context, aux) ⊢ next} {pure : Pure transform}
    (reading : FirstOrderInterpretation environment (.product nextType (.real .nonneg))
      (smcStepCode draw numerator transform))
    (drawReading : FirstOrderInterpretation environment (.product auxType (.real .nonneg)) draw)
    (numeratorReading : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) numerator)
    (transformMeasurable : ValueMeasurable (FirstOrderContext.cons auxType environment) nextType
      transform pure)
    (input : Env base context) {function : next.denote base → ENNReal}
    (measurable : ENNRealMeasurable nextType.space function) :
    lintegral (barycenter ((reading.kernel) input)) function =
      lintegral (barycenter ((drawReading.kernel) input)) (fun point =>
        ENNReal.mul
          (lintegral (numeratorReading.kernel (point, input))
            (fun weight => ENNReal.finite (weight)))
          (function (transform.eval base pure (point, input)))) := by
  rw [smcStepCode_kernel_reading auxType reading drawReading numeratorReading transformMeasurable]
  exact barycenterKernel_smcStep _ _ _ (smcStep_numerator_unbiased_reading auxType numeratorReading)
    _ input measurable

end Former

/-! ### Instances

Each instance's refinement goes from its SMC step to the program it already
delivers, through `ret_bind_lawRefines`, `ret_congr_lawRefines` and bind
congruence. A unit-weight draw first reassociates (`bind_assoc_lawRefines`).
-/
section Instances

variable {context : Ctx} {aux current next : Ty}

/-- A phrase read beneath a unit draw's binders, with any draw and its value
substituted back, is the phrase. -/
@[trust_claim] theorem unit_smcStep_subst {judgment : Judgment}
    (phrase : Phrase (aux :: context) judgment)
    (draw : (context, aux) ⊢ Ty.product aux (.real .nonneg)) {value : (context, aux) ⊢ aux}
    (head : value = .var .head) :
    (((phrase.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).rename
            (Renaming.lift (Renaming.lift (Renaming.weaken aux)))).subst
          (RePPL.Ch.Syntax.Binding.Substitution.lift
            (RePPL.Ch.Syntax.Binding.Substitution.single draw))).subst
        (RePPL.Ch.Syntax.Binding.Substitution.single value) = phrase := by
  subst head
  rw [Phrase.rename_comp, Phrase.subst_rename, Phrase.subst_comp]
  refine (Phrase.subst_congr phrase _ RePPL.Ch.Syntax.Binding.Substitution.id fun boundVar =>
      ?_).trans
    phrase.subst_id
  cases boundVar <;> rfl

/-- The same beneath the estimate's binder, where the phrase is weakened. -/
@[trust_claim] theorem unit_smcStep_weaken {judgment : Judgment}
    (phrase : Phrase (aux :: context) judgment)
    (draw : (context, aux) ⊢ Ty.product aux (.real .nonneg)) {value : (context, aux) ⊢ aux}
    (head : value = .var .head) :
    (((((phrase.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
              (.real .nonneg)).rename
            (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken aux))))).subst
          (RePPL.Ch.Syntax.Binding.Substitution.lift (RePPL.Ch.Syntax.Binding.Substitution.lift
            (RePPL.Ch.Syntax.Binding.Substitution.single draw)))).subst
        (RePPL.Ch.Syntax.Binding.Substitution.lift
          (RePPL.Ch.Syntax.Binding.Substitution.single value))) =
      phrase.weaken (.real .nonneg) := by
  subst head
  simp only [Phrase.weaken, Phrase.rename_comp, Phrase.subst_rename, Phrase.subst_comp]
  rw [← Phrase.subst_ofRenaming]
  exact Phrase.subst_congr phrase _ _ fun boundVar => by cases boundVar <;> rfl

/-- The SMC step at a unit-weight draw, on regions. -/
@[trust_claim] theorem smcStepCode_unit_lawRefines (sampler : context ⊢ Prob aux)
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) :
    Meaning.Rewrite.LawRefines
      (smcStepCode (.bind sampler (.ret Code.unitDraw)) numerator transform)
      (.bind sampler
        (.bind numerator (.ret (.pair (transform.weaken (.real .nonneg)) (.var .head))))) := by
  refine (Meaning.Rewrite.bind_assoc_lawRefines sampler (.ret Code.unitDraw) _).trans
    (Meaning.Rewrite.bind_congr_lawRefines sampler ?_)
  refine (Meaning.Rewrite.ret_bind_lawRefines (project_lawRefines _) _).trans
    ((Meaning.Rewrite.ret_bind_lawRefines (project_lawRefines _) _).trans ?_)
  refine (Meaning.Rewrite.LawRefines.of_eq ?_).trans (Meaning.Rewrite.bind_congr_lawRefines
    numerator
    (Meaning.Rewrite.ret_congr_lawRefines
      (value := .pair (transform.weaken (.real .nonneg))
        (.mul rfl (.snd (.pair (.var (.tail .head)) (.literal (.real .nonneg) ⟨1,
                by decide⟩))) (.var .head)))
      ?_))
  · show Code.bind ((((numerator.rename _).rename _).subst _).subst _)
        (Code.ret (Val.pair (((((transform.rename _).weaken _).rename _).subst _).subst _) _)) = _
    rw [unit_smcStep_subst numerator, unit_smcStep_weaken transform]
    all_goals rfl
  · intro region safe
    have weightSafe := safe.pair_second
    have unitSafe := weightSafe.binary_left.projectSecond_child
    refine ⟨Meaning.Safe.pair safe.pair_first weightSafe.binary_right,
      Probability.QuasiBorel.Hom.ext fun input => ?_⟩
    refine (Meaning.Safe.pairOn_apply _ _ _ safe.pair_first weightSafe.binary_right input).trans
      (Eq.trans ?_ (Meaning.Safe.pairOn_apply _ _ safe safe.pair_first weightSafe input).symm)
    refine congrArg (Prod.mk _) ?_
    refine Eq.trans ?_
      (Meaning.Safe.binaryOn_apply _ _ _ weightSafe weightSafe.binary_left weightSafe.binary_right
        input).symm
    rw [Meaning.Safe.projectSecondOn_apply _ weightSafe.binary_left unitSafe input,
      Meaning.Safe.pairOn_apply _ _ unitSafe unitSafe.pair_first unitSafe.pair_second input,
      Meaning.Safe.literalOn_apply]
    show _ = NNReal.mul (NNReal.ofRat 1 (by decide)) _
    rw [show NNReal.ofRat 1 (by decide) = NNReal.one from NNReal.ofRat_one, NNReal.one_mul]

/-- The SMC step with a returned weight, on regions. -/
@[trust_claim] theorem smcStepCode_value_lawRefines (sampler : context ⊢ Prob aux)
    (weight : (context, aux) ⊢ ℝ≥0) (transform : (context, aux) ⊢ next) :
    Meaning.Rewrite.LawRefines
      (smcStepCode (.bind sampler (.ret Code.unitDraw)) (.ret weight) transform)
      (.bind sampler (.ret (.pair transform weight))) := by
  refine (smcStepCode_unit_lawRefines sampler (.ret weight) transform).trans
    (Meaning.Rewrite.bind_congr_lawRefines sampler
      ((Meaning.Rewrite.ret_bind_lawRefines (Meaning.Rewrite.LawRefines.refl weight) _).trans
        (Meaning.Rewrite.LawRefines.of_eq ?_)))
  show Code.ret (Val.pair
      ((transform.weaken (.real .nonneg)).instantiate weight)
      weight) = _
  rw [Phrase.subst_single_rename]

/-- Propagation, on regions. -/
@[trust_claim] theorem propagate_lawRefines
    (sampler : context ⊢ Prob (Ty.product next (.real .nonneg))) :
    Meaning.Rewrite.LawRefines
      (smcStepCode sampler (.ret (.literal (.real .nonneg) ⟨1,
            by decide⟩)) (.var .head)) sampler := by
  refine (Meaning.Rewrite.bind_congr_lawRefines sampler ?_).trans
    (Meaning.Rewrite.bind_return_lawRefines sampler)
  refine (Meaning.Rewrite.ret_bind_lawRefines (project_lawRefines _) _).trans
    ((Meaning.Rewrite.ret_bind_lawRefines (project_lawRefines _) _).trans
      (Meaning.Rewrite.ret_congr_lawRefines fun region safe => ?_))
  show ∃ rewrittenSafe,
    _ = Meaning.Safe.meaningOn
        (Val.pair (Val.fst (Val.var .head))
          (Val.mul rfl (Val.snd (Val.var .head)) (Val.literal (.real .nonneg) ⟨1, by decide⟩)) :
          Val (Ty.product next (.real .nonneg) :: context) (Ty.product next (.real .nonneg)))
        region safe
  have pairSafe : Meaning.Safe
      (Val.pair (Val.fst (Val.var .head))
        (Val.mul rfl (Val.snd (Val.var .head)) (Val.literal (.real .nonneg) ⟨1, by decide⟩)) :
        Val (Ty.product next (.real .nonneg) :: context) (Ty.product next (.real .nonneg)))
      region := safe
  have weightSafe := pairSafe.pair_second
  refine ⟨Meaning.Safe.var _, Probability.QuasiBorel.Hom.ext fun input => ?_⟩
  refine Eq.trans ?_
    (Meaning.Safe.pairOn_apply _ _ pairSafe pairSafe.pair_first weightSafe input).symm
  refine Prod.ext ?_ ?_
  · exact (Meaning.Safe.projectFirstOn_apply _ pairSafe.pair_first
      pairSafe.pair_first.projectFirst_child input).symm
  · refine Eq.trans ?_
      (Meaning.Safe.binaryOn_apply _ _ _ weightSafe weightSafe.binary_left weightSafe.binary_right
        input).symm
    rw [Meaning.Safe.projectSecondOn_apply _ weightSafe.binary_left
        weightSafe.binary_left.projectSecond_child input,
      Meaning.Safe.literalOn_apply]
    show _ = NNReal.mul _ (NNReal.ofRat 1 (by decide))
    rw [show NNReal.ofRat 1 (by decide) = NNReal.one from NNReal.ofRat_one, NNReal.mul_one]

/-- Importance sampling, on regions. -/
@[trust_claim] theorem importance_lawRefines (sampler : context ⊢ Prob aux)
    (density : (context, aux) ⊢ Prob ℝ≥0) :
    Meaning.Rewrite.LawRefines
      (smcStepCode (.bind sampler (.ret Code.unitDraw)) density (.var .head))
      (.bind sampler (.bind density (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  smcStepCode_unit_lawRefines sampler density (.var .head)

end Instances
/-! ### Laws -/

section Laws

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {aux current next : Ty} {auxType : FirstOrder aux} {currentType : FirstOrder current}
  {nextType : FirstOrder next}

/-- The facts an SMC step needs to be a properly weighted sampler for a target, at
every encoded parameter: its parts' interpretations, a numerator unbiased for
some mean at each parameter, and the SMC step equation, which weights the draw's
barycenter by that mean and pushes it through the transform onto the target. -/
@[trust_claim] def SMCStepFacts (environment : FirstOrderContext context) (auxType : FirstOrder aux)
    (nextType : FirstOrder next) (encode : α → Env base context) {grade : Grade}
    (target : Code context grade next) (draw : context ⊢ Prob (Ty.product aux (.real .nonneg)))
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) : Prop :=
  ∃ (targetMeaning : FirstOrderInterpretation environment nextType target)
    (drawMeaning : FirstOrderInterpretation environment (.product auxType (.real .nonneg)) draw)
    (numeratorMeaning :
      FirstOrderInterpretation (FirstOrderContext.cons auxType environment) (.real .nonneg) numerator)
    (pure : Pure transform)
    (_ : ValueMeasurable (FirstOrderContext.cons auxType environment) nextType transform pure)
    (mean : α → aux.denote base → ENNReal),
    (∀ parameter,
        UnbiasedEstimate (mean parameter)
          (sectionAt (numeratorMeaning.kernel) (encode parameter))) ∧
      ∀ parameter function,
        ENNRealMeasurable nextType.space function →
          lintegral (barycenter ((drawMeaning.kernel) (encode parameter))) (fun point =>
              ENNReal.mul (mean parameter point)
                (function (transform.eval base pure (point, encode parameter)))) =
            lintegral (targetMeaning.kernel (encode parameter)) function

/-- The facts an SMC step over the current value needs to move a population from
one target to the next: the same as `SMCStepFacts` at every value, with the
SMC step equation binding the first target through the weighted barycenters. -/
@[trust_claim] def LaneSMCStepFacts (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (auxType : FirstOrder aux) (nextType : FirstOrder next)
    (encode : α → Env base context) (first : α → Measure currentType.space)
    (second : α → Measure nextType.space)
    (draw : (context, current) ⊢ Prob (Ty.product aux (.real .nonneg)))
    (numerator : (context, current, aux) ⊢ Prob ℝ≥0) (transform : (context, current, aux) ⊢ next) :
    Prop :=
  ∃ (drawMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      (.product auxType (.real .nonneg)) draw)
    (numeratorMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons auxType (FirstOrderContext.cons currentType environment))
      (.real .nonneg) numerator)
    (pure : Pure transform)
    (_ : ValueMeasurable
      (FirstOrderContext.cons auxType (FirstOrderContext.cons currentType environment))
      nextType transform pure)
    (mean : α → current.denote base → aux.denote base → ENNReal),
    (∀ parameter value,
        UnbiasedEstimate (mean parameter value)
          (sectionAt (numeratorMeaning.kernel) (value, encode parameter))) ∧
      ∀ parameter function,
        ENNRealMeasurable nextType.space function →
          lintegral (first parameter) (fun value =>
              lintegral (barycenter ((drawMeaning.kernel) (value, encode parameter))) (fun point =>
                ENNReal.mul (mean parameter value point)
                  (function (transform.eval base pure (point, value, encode parameter))))) =
            lintegral (second parameter) function

/-- The SMC step's barycenter at an input, at any first-order reading of it, of
its draw and of its numerator, with the numerator unbiased there for `mean`:
the draw's barycenter weighted by `mean` and pushed through the transform. -/
@[trust_claim] theorem smcStepCode_reading_mean (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))} {numerator : (context, aux) ⊢ Prob ℝ≥0}
    {transform : (context, aux) ⊢ next} {pure : Pure transform}
    (reading : FirstOrderInterpretation environment (.product nextType (.real .nonneg))
      (smcStepCode draw numerator transform))
    (drawReading : FirstOrderInterpretation environment (.product auxType (.real .nonneg)) draw)
    (numeratorReading : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) numerator)
    (transformMeasurable : ValueMeasurable (FirstOrderContext.cons auxType environment) nextType
      transform pure)
    {input : Env base context} {mean : aux.denote base → ENNReal}
    (unbiased : UnbiasedEstimate mean (sectionAt (numeratorReading.kernel) input))
    {function : next.denote base → ENNReal}
    (measurable : ENNRealMeasurable nextType.space function) :
    lintegral (barycenter ((reading.kernel) input)) function =
      lintegral (barycenter ((drawReading.kernel) input)) (fun point =>
        ENNReal.mul (mean point) (function (transform.eval base pure (point, input)))) := by
  rw [smcStepCode_reading_apply auxType reading drawReading numeratorReading transformMeasurable
      input measurable]
  apply lintegral_congr
  intro point
  have estimated := unbiased.mean_eq point
  rw [sectionAt_apply] at estimated
  exact congrArg (fun mean => ENNReal.mul mean _) estimated

/-- A numerator of one, at any first-order reading of it, is unbiased for the
constant one. -/
@[trust_claim] theorem one_unbiased_reading (environment : FirstOrderContext context)
    (auxType : FirstOrder aux) (input : Env base context)
    {numeratorMeaning : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) (.ret (.literal (.real .nonneg) ⟨1, by decide⟩))} :
    UnbiasedEstimate (fun _ => ENNReal.one) (sectionAt (numeratorMeaning.kernel) input) where
  probability := fun _ => (numeratorMeaning.kernel_isProbability _)
  mean_eq := fun point => by
    rw [sectionAt_apply, FirstOrderInterpretation.kernel_ret_eval rfl]
    simp only [phrase_eval]
    erw [lintegral_dirac _ _ (finite_weight_measurable (MeasurableMap.identity _))]
    change ENNReal.finite (NNReal.ofRat 1 (by decide)) = _
    exact congrArg ENNReal.finite NNReal.ofRat_one

/-- A numerator that returns a weight, at any first-order reading of it, is
unbiased for that weight. -/
@[trust_claim] theorem value_unbiased_reading (environment : FirstOrderContext context)
    (auxType : FirstOrder aux)
    (weight : ChurchValue (FirstOrderContext.cons auxType environment) (.real .nonneg))
    (input : Env base context)
    {numeratorMeaning : FirstOrderInterpretation (FirstOrderContext.cons auxType environment)
      (.real .nonneg) (.ret weight.value)} :
    UnbiasedEstimate (fun point => ENNReal.finite ((weight.eval (point, input))))
      (sectionAt (numeratorMeaning.kernel) input) where
  probability := fun _ => (numeratorMeaning.kernel_isProbability _)
  mean_eq := fun point => by
    rw [sectionAt_apply, FirstOrderInterpretation.kernel_ret_eval weight.evidence.pure]
    show lintegral (Measure.dirac _ (weight.eval (point, input))) _ = _
    erw [lintegral_dirac _ _ (finite_weight_measurable (MeasurableMap.identity _))]

/-- The sampler form: an SMC step with no incoming lane is a properly weighted
sampler for a target when, at every parameter, its draw's barycenter weighted by
the numerator's mean and pushed through the transform is the target. The exhibit
is `delivered`, which the SMC step refines to. -/
@[macro_inline, trust_claim] def smcStepSampler {grade : Grade}
    {encoding : Encoding source environment} {target : Code context grade next}
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))} {numerator : (context, aux) ⊢ Prob ℝ≥0}
    {transform : (context, aux) ⊢ next}
    (delivered : context ⊢ Prob (Ty.product next (.real .nonneg)))
    (refines : Meaning.Rewrite.KernelRefines (smcStepCode draw numerator transform) delivered)
    (facts : SMCStepFacts environment auxType nextType encoding.encode target draw numerator
      transform) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer source environment target
      encoding where
  exhibit := delivered
  holds := by
    refine (Weighted.Law.toLaw (e := environment) (o := nextType)
      (encode := encoding.encode) (measurable := encoding.measurable) ⟨_, ?_⟩).holds
    obtain ⟨targetMeaning, drawMeaning, numeratorMeaning, pure, transformMeasurable, mean,
      unbiased, moves⟩ := facts
    have smcStepReading :=
      smcStepCodeFirstOrder auxType drawMeaning numeratorMeaning transformMeasurable
    obtain ⟨samplerMeaning, agrees⟩ := refines smcStepReading
    refine law_view_of targetMeaning
      ⟨(samplerMeaning.kernel).precomp encoding.encode encoding.measurable, fun parameter => ?_,
        ⟨samplerMeaning, rfl⟩⟩
    refine properlyWeighted_iff_lintegral.mpr
      ⟨samplerMeaning.kernel_isProbability _, fun function measurable => ?_⟩
    rw [Kernel.precomp_apply, Kernel.precomp_apply, ← lintegral_barycenter _ measurable]
    rw [agrees]
    change lintegral (barycenter ((smcStepReading.kernel) _)) _ = _
    rw [smcStepCode_reading_mean auxType smcStepReading drawMeaning numeratorMeaning
        transformMeasurable (unbiased parameter) measurable,
      ← moves parameter function measurable]

end Laws

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

@[trust_claim] theorem bind_const_scale {domain codomain : Core.Law.QSpace}
    (law : SFinite.Law domain) (target : SFinite.Law codomain) :
    SFinite.bind law (Hom.constant domain (SFinite.object codomain) target) =
      SFinite.scale codomain (law.val Measure.Set.univ, target) := by
  apply SFinite.Law.ext
  apply Measure.ext
  intro region hRegion
  rw [SFinite.bind_val, Measure.bind_apply _ _ @hRegion, SFinite.scale_val,
    Measure.smul_apply_measurable _ _ @hRegion]
  change Measure.lintegral law.val (fun _ => target.val region) =
    ENNReal.mul (law.val Measure.Set.univ) (target.val region)
  rw [Measure.lintegral_const, ENNReal.mul_comm]

@[trust_claim] theorem bind_weighted_scale_point {next : Ty}
    (dist : Probability.Law (space (.real .nonneg))) (r : NNReal) (z : (space next).Carrier) :
    SFinite.bind (SFinite.ofProbability dist)
      (Hom.comp (SFinite.weightedPoint (space next))
        (QuasiBorel.Space.pair
          (Hom.comp SFinite.weightMul
            (QuasiBorel.Space.pair (Hom.constant _ SFinite.weightSpace (ENNReal.finite r)) finiteWeight))
          (Hom.constant _ (space next) z))) =
      SFinite.scale (space next)
        (ENNReal.finite r,
          SFinite.scale (space next)
            (Measure.lintegral dist.val.val ENNReal.finite, SFinite.pure (space next) z)) := by
  have hFactor :
      SFinite.bind (SFinite.ofProbability dist)
          (Hom.comp (SFinite.weightedPoint (space next))
            (QuasiBorel.Space.pair
              (Hom.comp SFinite.weightMul
                (QuasiBorel.Space.pair (Hom.constant _ SFinite.weightSpace (ENNReal.finite r))
                  finiteWeight))
              (Hom.constant _ (space next) z))) =
        SFinite.scale (space next)
          (ENNReal.finite r,
            SFinite.bind (SFinite.ofProbability dist)
              (Hom.comp (SFinite.weightedPoint (space next))
                (QuasiBorel.Space.pair finiteWeight (Hom.constant _ (space next) z)))) := by
    rw [← SFinite.weight_const (ENNReal.finite r) (SFinite.bind _ _), SFinite.weight_bind]
    refine congrArg (SFinite.bind (SFinite.ofProbability dist)) (Hom.ext fun w => ?_)
    change SFinite.scale (space next) (ENNReal.mul (ENNReal.finite r) (ENNReal.finite w),
        SFinite.pure (space next) z) =
      SFinite.weight (Hom.constant (space next) SFinite.weightSpace (ENNReal.finite r))
        (SFinite.scale (space next) (ENNReal.finite w, SFinite.pure (space next) z))
    rw [SFinite.weight_const, SFinite.scale_scale]
  rw [hFactor]
  refine congrArg (fun law => SFinite.scale (space next) (ENNReal.finite r, law)) ?_
  have hWeight :
      SFinite.bind (SFinite.ofProbability dist)
          (Hom.comp (SFinite.weightedPoint (space next))
            (QuasiBorel.Space.pair finiteWeight (Hom.constant _ (space next) z))) =
        SFinite.bind (SFinite.weight finiteWeight (SFinite.ofProbability dist))
          (Hom.constant (space (.real .nonneg)) (SFinite.object (space next))
            (SFinite.pure (space next) z)) := by
    rw [SFinite.bind_weight]
    rfl
  rw [hWeight, bind_const_scale, SFinite.weight_val,
    Measure.withDensity_apply _ _ (by exact (space (.real .nonneg)).toMeasurable.univ),
    Measure.restrict_univ]
  rfl

@[trust_claim] theorem smcStepCode_safe {context : Ctx} {aux next : Ty}
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    (drawSafe : Safe draw Measure.Set.univ)
    (numeratorSafe : Safe numerator Measure.Set.univ)
    (transformSafe : Safe transform Measure.Set.univ) :
    Safe (smcStepCode draw numerator transform) Measure.Set.univ :=
  Safe.bind drawSafe
    (Safe.bind (Safe.ret (Safe.projectFirst (Safe.var .head)))
      (Safe.bind (Safe.rename numerator (Renaming.lift (Renaming.weaken _)) numeratorSafe)
        (Safe.ret (Safe.pair
          (Safe.rename _ (Renaming.weaken (.real .nonneg))
            (Safe.rename transform (Renaming.lift (Renaming.weaken _)) transformSafe))
          (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var (.tail (.tail .head))))
            (Safe.var .head))))))

@[trust_claim] theorem smcStepCode_weightedLane {X : Core.Law.QSpace} {context : Ctx}
    {aux next : Ty} (encode : Hom X (environment context))
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    (stepSafe : Safe (smcStepCode draw numerator transform) Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ)
    (numeratorSafe : Safe numerator Measure.Set.univ)
    (transformSafe : Safe transform Measure.Set.univ)
    (mean : Hom (QuasiBorel.Space.product (space aux) X) SFinite.weightSpace)
    (unbiased : ∀ x u,
      Measure.lintegral (meaning numerator numeratorSafe (u, encode x)).val.val ENNReal.finite =
        mean (u, x))
    (x : X.Carrier) :
    SFinite.bind
        (Laws.embed .prob (space (.product next (.real .nonneg)))
          (meaning (smcStepCode draw numerator transform) stepSafe (encode x)))
        (SFinite.weightedLane (space next)) =
      SFinite.map
        (Hom.comp (meaning transform transformSafe)
          (QuasiBorel.Space.pair (Hom.identity (space aux))
            (Hom.constant (space aux) (environment context) (encode x))))
        (SFinite.weight (Density.Law.sectionWeight mean x)
          (SFinite.bind
            (Laws.embed .prob (space (.product aux (.real .nonneg)))
              (meaning draw drawSafe (encode x)))
            (SFinite.weightedLane (space aux)))) := by
  let numeratorAt := numerator.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))
  let transformed :=
    (transform.rename (Renaming.lift (Renaming.weaken (Ty.product aux (.real .nonneg))))).weaken
      (.real .nonneg)
  let retVal : Val (.real .nonneg :: aux :: Ty.product aux (.real .nonneg) :: context)
      (Ty.product next (.real .nonneg)) :=
    .pair transformed (.mul rfl (.projectSecond (.var (.tail (.tail .head)))) (.var .head))
  let projSafe : Safe (.ret (.projectFirst (.var .head)) :
      Code (Ty.product aux (.real .nonneg) :: context) .prob aux) Measure.Set.univ :=
    Safe.ret (Safe.projectFirst (Safe.var .head))
  let numAtSafe : Safe numeratorAt Measure.Set.univ :=
    Safe.rename numerator (Renaming.lift (Renaming.weaken _)) numeratorSafe
  let transSafe : Safe transformed Measure.Set.univ :=
    Safe.rename _ (Renaming.weaken (.real .nonneg))
      (Safe.rename transform (Renaming.lift (Renaming.weaken _)) transformSafe)
  let retValSafe : Safe retVal Measure.Set.univ :=
    Safe.pair transSafe
      (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var (.tail (.tail .head)))) (Safe.var .head))
  let step3Safe : Safe (.bind numeratorAt (.ret retVal)) Measure.Set.univ :=
    Safe.bind numAtSafe (Safe.ret retValSafe)
  let step2Safe : Safe (.bind (.ret (.projectFirst (.var .head))) (.bind numeratorAt (.ret retVal)))
      Measure.Set.univ :=
    Safe.bind projSafe step3Safe
  let transHom : Hom (space aux) (space next) :=
    Hom.comp (meaning transform transformSafe)
      (QuasiBorel.Space.pair (Hom.identity (space aux))
        (Hom.constant (space aux) (environment context) (encode x)))
  unfold smcStepCode
  erw [bind_embed_everywhere draw _ stepSafe drawSafe step2Safe (encode x),
    SFinite.bind_assoc, SFinite.weight_bind, SFinite.map_bind]
  refine congrArg (SFinite.bind (Laws.embed .prob (space (.product aux (.real .nonneg)))
      (meaning draw drawSafe (encode x)))) (Hom.ext fun lane => ?_)
  change SFinite.bind
      (Laws.embed .prob (space (.product next (.real .nonneg)))
        (meaning (.bind (.ret (.projectFirst (.var .head))) (.bind numeratorAt (.ret retVal)))
          step2Safe (lane, encode x)))
      (SFinite.weightedLane (space next)) =
    SFinite.map transHom (SFinite.weight (Density.Law.sectionWeight mean x)
      (SFinite.weightedLane (space aux) lane))
  erw [bind_embed_everywhere (.ret (.projectFirst (.var .head))) (.bind numeratorAt (.ret retVal))
      step2Safe projSafe step3Safe (lane, encode x),
    Safe.Rules.ret_everywhere_of _ projSafe (Safe.projectFirst (Safe.var .head)) (lane, encode x),
    Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
  let projVal : Val (Ty.product aux (.real .nonneg) :: context) aux := .projectFirst (.var .head)
  have hProj : meaning projVal (Safe.projectFirst (Safe.var .head)) (lane, encode x) = lane.1 := by
    rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply]
    rfl
  change SFinite.bind
      (Laws.embed .prob (space (.product next (.real .nonneg)))
        (meaning (.bind numeratorAt (.ret retVal)) step3Safe
          (meaning projVal (Safe.projectFirst (Safe.var .head)) (lane, encode x),
            lane, encode x)))
      (SFinite.weightedLane (space next)) = _
  rw [hProj]
  erw [bind_embed_everywhere numeratorAt (.ret retVal) step3Safe numAtSafe (Safe.ret retValSafe)
      (lane.1, lane, encode x),
    SFinite.bind_assoc]
  have hNum : meaning numeratorAt numAtSafe (lane.1, lane, encode x) =
      meaning numerator numeratorSafe (lane.1, encode x) :=
    rename_at numerator numeratorSafe (Renaming.lift (Renaming.weaken _)) numAtSafe
      (lane.1, lane, encode x) (lane.1, encode x) fun boundVar => by
        cases boundVar <;> rfl
  rw [hNum]
  have hCont :
      Hom.comp (SFinite.extend (SFinite.weightedLane (space next)))
        (Hom.comp (Laws.embed .prob (space (.product next (.real .nonneg))))
          (Hom.comp (meaning (.ret retVal) (Safe.ret retValSafe))
            (QuasiBorel.Space.pair (Hom.identity (space (.real .nonneg)))
              (Hom.constant (space (.real .nonneg)) _ (lane.1, lane, encode x))))) =
      Hom.comp (SFinite.weightedPoint (space next))
        (QuasiBorel.Space.pair
          (Hom.comp SFinite.weightMul
            (QuasiBorel.Space.pair (Hom.constant _ SFinite.weightSpace (ENNReal.finite lane.2))
              finiteWeight))
          (Hom.constant _ (space next) (transHom lane.1))) := by
    apply Hom.ext
    intro w
    change SFinite.bind
        (Laws.embed .prob (space (.product next (.real .nonneg)))
          (meaning (.ret retVal) (Safe.ret retValSafe) (w, lane.1, lane, encode x)))
        (SFinite.weightedLane (space next)) =
      SFinite.weightedPoint (space next)
        (ENNReal.mul (ENNReal.finite lane.2) (ENNReal.finite w), transHom lane.1)
    rw [Safe.Rules.ret_everywhere_of retVal (Safe.ret retValSafe) retValSafe
        (w, lane.1, lane, encode x),
      Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    have hTransEval : meaning transformed transSafe (w, lane.1, lane, encode x) =
        transHom lane.1 := by
      have hStep1 : meaning transformed transSafe (w, lane.1, lane, encode x) =
          meaning (transform.rename (Renaming.lift (Renaming.weaken _)))
            (Safe.rename transform (Renaming.lift (Renaming.weaken _)) transformSafe)
            (lane.1, lane, encode x) :=
        rename_at _ (Safe.rename transform (Renaming.lift (Renaming.weaken _)) transformSafe)
          (Renaming.weaken (.real .nonneg)) transSafe (w, lane.1, lane, encode x)
          (lane.1, lane, encode x) fun _ => rfl
      have hStep2 : meaning (transform.rename (Renaming.lift (Renaming.weaken _)))
            (Safe.rename transform (Renaming.lift (Renaming.weaken _)) transformSafe)
            (lane.1, lane, encode x) =
          meaning transform transformSafe (lane.1, encode x) :=
        rename_at transform transformSafe (Renaming.lift (Renaming.weaken _)) _
          (lane.1, lane, encode x) (lane.1, encode x) fun boundVar => by
            cases boundVar <;> rfl
      exact hStep1.trans hStep2
    have hMulEval : meaning (.mul rfl (.projectSecond (.var (.tail (.tail .head)))) (.var .head))
        (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var (.tail (.tail .head))))
          (Safe.var .head)) (w, lane.1, lane, encode x) = NNReal.mul lane.2 w := by
      rw [Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var (.tail (.tail .head))))
          (Safe.var .head),
        Safe.Rules.projectSecond_apply _ _ (Safe.var (.tail (.tail .head))),
        Safe.Values.var_apply
          (context := .real .nonneg :: aux :: Ty.product aux (.real .nonneg) :: context)
          (.tail (.tail .head)) (Safe.var (.tail (.tail .head)))
          (w, lane.1, lane, encode x),
        Safe.Values.var_apply
          (context := .real .nonneg :: aux :: Ty.product aux (.real .nonneg) :: context)
          .head (Safe.var .head) (w, lane.1, lane, encode x)]
      rfl
    have hPairEval : meaning retVal retValSafe (w, lane.1, lane, encode x) =
        (transHom lane.1, NNReal.mul lane.2 w) := by
      rw [Safe.Rules.pair_apply _ _ retValSafe transSafe
        (Safe.binary (.mul rfl) (Safe.projectSecond (Safe.var (.tail (.tail .head))))
          (Safe.var .head))]
      exact Prod.ext hTransEval hMulEval
    rw [hPairEval]
    change SFinite.weightedPoint (space next)
        (ENNReal.finite (NNReal.mul lane.2 w), transHom lane.1) = _
    rw [← ENNReal.finite_mul_finite]
  erw [hCont]
  refine (bind_weighted_scale_point (meaning numerator numeratorSafe (lane.1, encode x)) lane.2
      (transHom lane.1)).trans ?_
  rw [unbiased x lane.1]
  change SFinite.scale (space next)
      (ENNReal.finite lane.2,
        SFinite.scale (space next) (mean (lane.1, x), SFinite.pure (space next) (transHom lane.1))) =
    SFinite.map transHom
      (SFinite.weight (Density.Law.sectionWeight mean x)
        (SFinite.scale (space aux) (ENNReal.finite lane.2, SFinite.pure (space aux) lane.1)))
  rw [← SFinite.weight_const (ENNReal.finite lane.2) (SFinite.pure (space aux) lane.1),
    SFinite.weight_weight, SFinite.weight_pure, SFinite.scale_natural, SFinite.map_pure]
  change SFinite.scale (space next)
      (ENNReal.finite lane.2,
        SFinite.scale (space next) (mean (lane.1, x), SFinite.pure (space next) (transHom lane.1))) =
    SFinite.scale (space next)
      (ENNReal.mul (ENNReal.finite lane.2) (mean (lane.1, x)),
        SFinite.pure (space next) (transHom lane.1))
  exact SFinite.scale_scale (ENNReal.finite lane.2) (mean (lane.1, x))
    (SFinite.pure (space next) (transHom lane.1))

/-- Law-level SMC step facts at arbitrary QBS encoding, auxiliary type, and
target type, with no `FirstOrder` premises. -/
@[trust_claim] def SMCStepFactsAt {X : Core.Law.QSpace} {context : Ctx} {aux next : Ty}
    (encode : Hom X (environment context)) {grade : Grade}
    (target : Code context grade next)
    (draw : context ⊢ Prob (Ty.product aux (.real .nonneg)))
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) : Prop :=
  ∃ (targetSafe : Safe target Measure.Set.univ)
    (drawSafe : Safe draw Measure.Set.univ)
    (numeratorSafe : Safe numerator Measure.Set.univ)
    (transformSafe : Safe transform Measure.Set.univ)
    (mean : Hom (QuasiBorel.Space.product (space aux) X) SFinite.weightSpace),
    (∀ x u,
        Measure.lintegral (meaning numerator numeratorSafe (u, encode x)).val.val ENNReal.finite =
          mean (u, x)) ∧
      ∀ x,
        SFinite.map
          (Hom.comp (meaning transform transformSafe)
            (QuasiBorel.Space.pair (Hom.identity (space aux))
              (Hom.constant (space aux) (environment context) (encode x))))
          (SFinite.weight (Density.Law.sectionWeight mean x)
            (SFinite.bind
              (Laws.embed .prob (space (.product aux (.real .nonneg)))
                (meaning draw drawSafe (encode x)))
              (SFinite.weightedLane (space aux)))) =
        Laws.embed grade (space next) (meaning target targetSafe (encode x))

/-- Law-level SMC step sampler: any refinement of `smcStepCode` satisfying
`SMCStepFactsAt` answers `Exact.Law.weightedSamplerAt` at arbitrary QBS
encoding, auxiliary type, and result type. -/
@[macro_inline, trust_claim] def smcStepSamplerAt {X : Core.Law.QSpace} {context : Ctx}
    {aux next : Ty} {encode : Hom X (environment context)} {grade : Grade}
    {target : Code context grade next}
    {draw : context ⊢ Prob (Ty.product aux (.real .nonneg))}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    (delivered : context ⊢ Prob (Ty.product next (.real .nonneg)))
    (refines : Meaning.Rewrite.LawRefines (smcStepCode draw numerator transform) delivered)
    (facts : SMCStepFactsAt encode target draw numerator transform) :
    Core.Law.LawAnswer (Exact.Law.weightedSamplerAt encode next) target where
  exhibit := delivered
  holds := by
    obtain ⟨targetSafe, drawSafe, numeratorSafe, transformSafe, mean, unbiased, moves⟩ := facts
    let stepSafe := smcStepCode_safe drawSafe numeratorSafe transformSafe
    obtain ⟨deliveredSafe, hLawEq⟩ := refines Measure.Set.univ stepSafe
    refine ⟨Hom.comp (Laws.embed grade (space next)) (meaning target targetSafe),
      Hom.comp (Laws.embed .prob (space (.product next (.real .nonneg))))
        (meaning delivered deliveredSafe),
      Core.Law.lawDenotation target targetSafe, fun x => ?_, ⟨deliveredSafe, rfl⟩⟩
    have hPoint : meaning delivered deliveredSafe (encode x) =
        meaning (smcStepCode draw numerator transform) stepSafe (encode x) := by
      have hOn := congrArg (fun f => f ⟨encode x, trivial⟩) hLawEq
      exact (meaningOn_eq_meaning delivered deliveredSafe deliveredSafe ⟨encode x, trivial⟩).symm.trans
        (hOn.trans (meaningOn_eq_meaning _ stepSafe stepSafe ⟨encode x, trivial⟩))
    change SFinite.bind
        (Laws.embed .prob (space (.product next (.real .nonneg)))
          (meaning delivered deliveredSafe (encode x)))
        (SFinite.weightedLane (space next)) =
      Laws.embed grade (space next) (meaning target targetSafe (encode x))
    rw [hPoint, smcStepCode_weightedLane encode stepSafe drawSafe numeratorSafe transformSafe
      mean unbiased x, moves x]

end LawQBS

end RePPL.Inference.Weighted.Estimators.Step
