import RePPL.Ag.Templates.InvolutiveSimplify
import RePPL.Ag.Templates.Estimate
import RePPL.Ag.Weighted.Compose
import RePPL.Ag.Continuous.SMC
import Problib.Inference.Sequential
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Stages: one weighted draw from a reciprocal draw and a numerator estimate.

A stage draws an auxiliary value `u` with a weight `r`, reads a numerator
estimate `e` at `u`, and returns a transformed value at `u` with weight
`r · e` (`stageCode`). The numerator and the transform read `u` through a
returned projection of the drawn pair, so neither reads `r`. Problib's
`stageKernel` is the stage's kernel (`stageCode_kernel`), and
`barycenterKernel_stage` computes its barycenter: the draw's barycenter,
weighted by the numerator's mean and pushed through the transform
(`stageCode_apply`).

A stage's facts (`StageFacts`, `LaneStageFacts`) are its parts'
interpretations, a mean the numerator is unbiased for, and the stage equation.
They give a properly weighted sampler (`stageSampler`), `propagate`'s law
(`stageCode_law`) and a move's (`stageLane_law`), each at any program the stage
refines to. The instances keep their programs through one refinement each:

* `importance_refines`: importance is the stage at a sampler's unit-weight
  draws, with the density estimate as numerator;
* `propagate_refines`: `propagate` is the stage at numerator one;
* `rejuvenate_refines`: `rejuvenate`'s lane is the reweighted stage at an
  invariant move's unit-weight draws.

The refinements reassociate a unit-weight draw (`bind_assoc_refines`) and drop
a returned head (`bind_ret_head_refines`), stated here beside their only
users.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure

/-- A bind whose source is a bind of a probability program reassociates: the
outer continuation moves beneath the inner one, renamed past the first value.
The source's grade is `.prob`, so the two grades agree by reduction. -/
@[trust_claim] theorem bind_assoc_refines {context : Ctx} {first middle ty : Ty} {inner outer : Grade}
    (program : Code context .prob first) (next : Code (first :: context) inner middle)
    (body : Code (middle :: context) outer ty) :
    Phrase.Refines
      (@Phrase.bind context middle ty (Grade.join .prob inner) outer
        (@Phrase.bind context first middle .prob inner program next) body)
      (@Phrase.bind context first ty .prob (Grade.join inner outer) program
        (@Phrase.bind (first :: context) middle ty inner outer next
          (body.rename (Renaming.lift (Renaming.weaken first))))) := by
  intro environment result interpretation
  obtain ⟨middleType, sourceMeaning, bodyMeaning, sourceDerivation, bodyDerivation, same⟩ :=
    interpretation.derivation
  obtain ⟨firstType, programMeaning, nextMeaning, programDerivation, nextDerivation,
    sourceSame⟩ := sourceDerivation
  let bodyReading : Interpretation (FirstOrderContext.cons middleType environment) result body :=
    ⟨bodyMeaning, bodyDerivation⟩
  refine ⟨Interpretation.bind ⟨programMeaning, programDerivation⟩
    (Interpretation.bind ⟨nextMeaning, nextDerivation⟩
      (bodyReading.rename
        (FirstOrderContext.cons middleType (FirstOrderContext.cons firstType environment))
        (Renaming.lift (Renaming.weaken first)))), fun input => ?_⟩
  show (Meaning.bind _ _).kernel input = interpretation.meaning.kernel input
  rw [same, Meaning.bind_apply, Meaning.bind_apply, sourceSame, Meaning.bind_apply,
    Measure.bind_assoc]
  refine congrArg (Measure.bind _) (Kernel.ext fun value => ?_)
  rw [Kernel.precomp_apply, Kernel.comp_apply, Kernel.precomp_apply]
  show (Meaning.bind nextMeaning _).kernel (value, input) = _
  rw [Meaning.bind_apply]
  refine congrArg (Measure.bind _) (Kernel.ext fun point => ?_)
  rw [Kernel.precomp_apply, Kernel.precomp_apply]
  change ⟦bodyReading⟧ (Renaming.eval base (Renaming.lift (Renaming.weaken first))
    (point, value, input)) = ⟦bodyReading⟧ (point, input)
  rw [Renaming.eval_lift, Renaming.eval_weaken]

/-- Binding a probability program and returning its value is the program. -/
@[trust_claim] theorem bind_ret_head_refines {context : Ctx} {ty : Ty} (program : Code context .prob ty) :
    Phrase.Refines (.bind program (.ret (.var .head))) program := by
  intro environment result interpretation
  obtain ⟨_, sourceMeaning, _, sourceDerivation, _, _⟩ := interpretation.derivation
  let reading : Interpretation environment result program := ⟨sourceMeaning, sourceDerivation⟩
  refine ⟨reading, fun input => ?_⟩
  show reading.meaning.kernel input = interpretation.meaning.kernel input
  rw [Interpretation.unique interpretation
    (reading.bind (Interpretation.ret (.var .head) (ValueMeasurable.var _ .head))),
    Interpretation.bind_ret_apply]
  exact (Measure.map_id _).symm

/-- Binding a returned value is its continuation with the value substituted
for the bound variable, as written: `ret_bind_refines` without the head
projection's reduction, for a value whose syntax is not known. -/
@[trust_claim] theorem ret_bind_subst_refines {context : Ctx} {first ty : Ty} {right : Grade}
    (value : context ⊢ first) (body : Code (first :: context) right ty) :
    Phrase.Refines (.bind (.ret value) body)
      (body.subst (RePPL.Ch.Substitution.id.cons value)) := by
  intro environment result interpretation
  obtain ⟨firstType, pure, measurable, bodyReading, reads⟩ := return_bind_reads interpretation
  let measurableSubstitution :=
    (MeasurableSubstitution.id environment).cons firstType measurable
  refine ⟨bodyReading.subst environment _ measurableSubstitution, fun input => ?_⟩
  rw [reads]
  change ⟦bodyReading⟧ (RePPL.Ch.Substitution.eval base _ measurableSubstitution.pure input) = _
  rw [eval_cons _ _ measurableSubstitution.pure]
  exact congrArg (fun point => ⟦bodyReading⟧ point)
    (Prod.ext rfl (RePPL.Ch.Substitution.eval_id base
      (MeasurableSubstitution.id environment).pure input))

end RePPL.Ch.Semantics

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Real
open Problib.Inference
open Ch Ch.Semantics
open RePPL.Ag.Continuous

/-! ### The former -/

section Former

variable {context : Ctx} {aux next : Ty}

/-- A stage: draw `(u, r)`, read the numerator estimate `e` at `u`, and return
the transform at `u` with weight `r · e`. -/
@[trust_claim] def stageCode (draw : context ⊢ Prob (Ty.product aux .nnreal))
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) :
    context ⊢ Prob (Ty.product next .nnreal) :=
  .bind draw (.bind (.ret (.fst (.var .head)))
    (.bind (numerator.rename (Renaming.lift (Renaming.weaken (Ty.product aux .nnreal))))
      (.ret (.pair
        ((transform.rename (Renaming.lift (Renaming.weaken (Ty.product aux .nnreal)))).weaken
          .nnreal)
        (.nnrealMul (.snd (.var (.tail (.tail .head)))) (.var .head))))))

variable {environment : FirstOrderContext context} {auxType : FirstOrder aux}
  {nextType : FirstOrder next}

/-- A pair of an environment and an auxiliary value, read as the context the
auxiliary value extends. -/
@[trust_claim] abbrev stageSwap (context : Ctx) (aux : Ty) :
    Env base context × aux.denote base → Env base (aux :: context) :=
  fun point => (point.2, point.1)

/-- A context's head, moved to the right of the pair. -/
@[trust_claim] theorem stage_swap_measurable (environment : FirstOrderContext context)
    (auxType : FirstOrder aux) :
    MeasurableMap (Space.product environment.space auxType.space)
      (FirstOrderContext.cons auxType environment).space (stageSwap context aux) :=
  Space.pair_measurable (Space.second_measurable _ _) (Space.first_measurable _ _)

/-- The stage's interpretation from its draw's, its numerator's and its
transform's. -/
@[trust_claim] noncomputable def stageCode_interpretation (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux .nnreal)}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    {pure : Pure transform}
    (drawMeaning : Interpretation environment (.product auxType .nnreal) draw)
    (numeratorMeaning :
      Interpretation (FirstOrderContext.cons auxType environment) .nnreal numerator)
    (transformMeasurable :
      ValueMeasurable (FirstOrderContext.cons auxType environment) nextType transform pure) :
    Interpretation environment (.product nextType .nnreal) (stageCode draw numerator transform) :=
  let drawn := FirstOrderContext.cons (.product auxType .nnreal) environment
  let read := FirstOrderContext.cons auxType drawn
  let estimated := FirstOrderContext.cons .nnreal read
  drawMeaning.bind
    ((Interpretation.ret _ (ValueMeasurable.fst (leftType := auxType) (rightType := .nnreal)
        (ValueMeasurable.var drawn .head))).bind
      ((numeratorMeaning.rename read (Renaming.lift (Renaming.weaken _))).bind
        (Interpretation.ret _ (ValueMeasurable.pair
          (ValueMeasurable.rename
            (ValueMeasurable.rename transformMeasurable read (Renaming.lift (Renaming.weaken _)))
            estimated (Renaming.weaken .nnreal))
          (ValueMeasurable.nnrealMul
            (ValueMeasurable.snd (leftType := auxType) (rightType := .nnreal)
              (ValueMeasurable.var estimated (.tail (.tail .head))))
            (ValueMeasurable.var estimated .head))))))

/-- The stage's kernel is Problib's `stageKernel` of its draw, its numerator and
its transform. -/
@[trust_claim] theorem stageCode_kernel (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux .nnreal)}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    {pure : Pure transform}
    (drawMeaning : Interpretation environment (.product auxType .nnreal) draw)
    (numeratorMeaning :
      Interpretation (FirstOrderContext.cons auxType environment) .nnreal numerator)
    (transformMeasurable :
      ValueMeasurable (FirstOrderContext.cons auxType environment) nextType transform pure) :
    ⟦stageCode_interpretation auxType drawMeaning numeratorMeaning transformMeasurable⟧ =
      stageKernel ⟦drawMeaning⟧ drawMeaning.meaning.sfinite
        (⟦numeratorMeaning⟧.precomp (stageSwap context aux)
          (stage_swap_measurable environment auxType))
        (numeratorMeaning.meaning.sfinite.precomp (stageSwap context aux)
          (stage_swap_measurable environment auxType))
        (fun point => transform.eval base pure (stageSwap context aux point))
        (MeasurableMap.comp transformMeasurable (stage_swap_measurable environment auxType)) := by
  apply Kernel.ext
  intro input
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [stageKernel_apply _ _ _ _ _ _ _ measurable]
  show lintegral ((Meaning.bind _ _).kernel input) function = _
  rw [Meaning.bind_apply, Measure.lintegral_bind _ _ measurable]
  apply lintegral_congr
  intro drawn
  rw [Kernel.precomp_apply]
  show lintegral ((Meaning.bind (Meaning.ret _ _) _).kernel _) function = _
  rw [Meaning.ret_bind_apply]
  show lintegral ((Meaning.bind _ _).kernel _) function = _
  rw [Meaning.bind_apply, Measure.lintegral_bind _ _ measurable, Kernel.precomp_apply,
    Interpretation.rename_apply, Renaming.eval_lift, Renaming.eval_weaken]
  change lintegral (⟦numeratorMeaning⟧ (drawn.1, input)) _ = _
  apply lintegral_congr
  intro estimate
  rw [Kernel.precomp_apply]
  show lintegral ((Meaning.ret _ _).kernel _) function = _
  rw [ret_kernel, lintegral_dirac _ _ measurable]
  refine congrArg function (Prod.ext ?_ rfl)
  change ((transform.rename _).rename _).eval base _ _ = _
  rw [Phrase.eval_rename, Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken, Renaming.eval_lift]
  rfl

/-- The numerator's mean is an unbiased estimate's: its own integral. -/
@[trust_claim] theorem stage_numerator_unbiased (auxType : FirstOrder aux)
    {numerator : (context, aux) ⊢ Prob ℝ≥0}
    (numeratorMeaning :
      Interpretation (FirstOrderContext.cons auxType environment) .nnreal numerator) :
    UnbiasedEstimate
      (fun point => lintegral (⟦numeratorMeaning⟧ (stageSwap context aux point))
        (fun weight => ENNReal.finite weight))
      (⟦numeratorMeaning⟧.precomp (stageSwap context aux)
          (stage_swap_measurable environment auxType)) where
  probability := fun point => numeratorMeaning.probability (point.2, point.1)
  mean_eq := fun _ => rfl

/-- The stage's barycenter at an input is the draw's, weighted by the
numerator's mean at each auxiliary value and pushed through the transform:
`barycenterKernel_stage` read through the interpretations. -/
@[trust_claim] theorem stageCode_apply (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux .nnreal)}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    {pure : Pure transform}
    (drawMeaning : Interpretation environment (.product auxType .nnreal) draw)
    (numeratorMeaning :
      Interpretation (FirstOrderContext.cons auxType environment) .nnreal numerator)
    (transformMeasurable :
      ValueMeasurable (FirstOrderContext.cons auxType environment) nextType transform pure)
    (input : Env base context) {function : next.denote base → ENNReal}
    (measurable : ENNRealMeasurable nextType.space function) :
    lintegral (barycenter
        (⟦stageCode_interpretation auxType drawMeaning numeratorMeaning transformMeasurable⟧
          input))
        function =
      lintegral (barycenter (⟦drawMeaning⟧ input)) (fun point =>
        ENNReal.mul (lintegral (⟦numeratorMeaning⟧ (point, input))
            (fun weight => ENNReal.finite weight))
          (function (transform.eval base pure (point, input)))) := by
  rw [stageCode_kernel auxType]
  exact barycenterKernel_stage _ _ _ (stage_numerator_unbiased auxType numeratorMeaning) _ input
    measurable

end Former

/-! ### Instances

Each instance's refinement goes from its stage to the program it already
delivers, through `ret_bind_refines`, `ret_congr_refines` and bind
congruence. A unit-weight draw first reassociates (`bind_assoc_refines`).
-/

section Instances

variable {context : Ctx} {aux current next : Ty}

/-- A phrase read beneath a unit draw's binders, with any draw and its value
substituted back, is the phrase. -/
@[trust_claim] theorem unit_stage_subst {judgment : Judgment} (phrase : Phrase (aux :: context) judgment)
    (draw : (context, aux) ⊢ Ty.product aux .nnreal) {value : (context, aux) ⊢ aux}
    (head : value = .var .head) :
    (((phrase.rename (Renaming.lift (Renaming.weaken (Ty.product aux .nnreal)))).rename
        (Renaming.lift (Renaming.lift (Renaming.weaken aux)))).subst
        (RePPL.Ch.Substitution.lift (RePPL.Ch.Substitution.id.cons draw))).subst
      (RePPL.Ch.Substitution.id.cons value) = phrase := by
  subst head
  rw [Phrase.rename_comp, Phrase.subst_rename, Phrase.subst_comp]
  refine (Phrase.subst_congr phrase _ RePPL.Ch.Substitution.id fun boundVar => ?_).trans
    phrase.subst_id
  cases boundVar <;> rfl

/-- The same beneath the estimate's binder, where the phrase is weakened. -/
@[trust_claim] theorem unit_stage_weaken {judgment : Judgment} (phrase : Phrase (aux :: context) judgment)
    (draw : (context, aux) ⊢ Ty.product aux .nnreal) {value : (context, aux) ⊢ aux}
    (head : value = .var .head) :
    (((((phrase.rename (Renaming.lift (Renaming.weaken (Ty.product aux .nnreal)))).weaken
        .nnreal).rename (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken aux))))).subst
        (RePPL.Ch.Substitution.lift (RePPL.Ch.Substitution.lift
          (RePPL.Ch.Substitution.id.cons draw)))).subst
      (RePPL.Ch.Substitution.lift (RePPL.Ch.Substitution.id.cons value))) =
      phrase.weaken .nnreal := by
  subst head
  simp only [Phrase.weaken, Phrase.rename_comp, Phrase.subst_rename, Phrase.subst_comp]
  rw [← Phrase.subst_ofRenaming]
  exact Phrase.subst_congr phrase _ _ fun boundVar => by cases boundVar <;> rfl

/-- A stage whose draw is a program at unit weight reads the numerator at the
program's draw and returns the draw with the estimate. -/
@[trust_claim] theorem stageCode_unit_refines (sampler : context ⊢ Prob aux)
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) :
    Phrase.Refines (stageCode (.bind sampler (.ret Code.unitDraw)) numerator transform)
      (.bind sampler (.bind numerator
        (.ret (.pair (transform.weaken .nnreal) (.var .head))))) := by
  refine (bind_assoc_refines sampler (.ret Code.unitDraw) _).trans
    (bind_congr_sound sampler ?_)
  refine (ret_bind_refines _ _).trans ((ret_bind_refines _ _).trans ?_)
  refine (Phrase.Refines.of_eq ?_).trans (bind_congr_sound numerator (ret_congr_refines
    (value := .pair (transform.weaken .nnreal)
      (.nnrealMul (.snd (.pair (.var (.tail .head)) (.nnrat 1))) (.var .head))) ?_))
  · show Code.bind ((((numerator.rename _).rename _).subst _).subst _)
        (Code.ret (Val.pair (((((transform.rename _).weaken _).rename _).subst _).subst _) _)) = _
    rw [unit_stage_subst numerator, unit_stage_weaken transform]
    all_goals rfl
  · intro pure
    refine ⟨Bool.and_eq_true_iff.mpr ⟨Pure.left pure, rfl⟩,
      funext fun input => Prod.ext rfl ?_⟩
    show _ = NNReal.mul (base.nnrealLiteral 1) _
    rw [show base.nnrealLiteral 1 = NNReal.one from NNReal.ofRat_one, NNReal.one_mul]
    try rfl

/-- A stage at a program's unit-weight draws whose numerator returns a weight
is the program's draw, transformed, at that weight. -/
@[trust_claim] theorem stageCode_value_refines (sampler : context ⊢ Prob aux)
    (weight : (context, aux) ⊢ ℝ≥0) (transform : (context, aux) ⊢ next) :
    Phrase.Refines (stageCode (.bind sampler (.ret Code.unitDraw)) (.ret weight) transform)
      (.bind sampler (.ret (.pair transform weight))) := by
  refine (stageCode_unit_refines sampler (.ret weight) transform).trans
    (bind_congr_sound sampler ((ret_bind_subst_refines weight _).trans
      (Phrase.Refines.of_eq ?_)))
  show Code.ret (Val.pair ((transform.weaken .nnreal).subst
    (RePPL.Ch.Substitution.id.cons weight)) weight) = _
  rw [weaken_subst_cons]

/-- `propagate`'s stage: the sampler's draw at weight one through the identity
transform. -/
@[trust_claim] theorem propagate_refines (sampler : context ⊢ Prob (Ty.product next .nnreal)) :
    Phrase.Refines (stageCode sampler (.ret (.nnrat 1)) (.var .head)) sampler := by
  refine (bind_congr_sound sampler ?_).trans (bind_ret_head_refines sampler)
  refine (ret_bind_refines _ _).trans ((ret_bind_refines _ _).trans
    (ret_congr_refines fun pure => ?_))
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.left pure), Pure.left (Pure.right pure)⟩,
    funext fun input => Prod.ext rfl ?_⟩
  show _ = NNReal.mul _ (base.nnrealLiteral 1)
  rw [show base.nnrealLiteral 1 = NNReal.one from NNReal.ofRat_one, NNReal.mul_one]
  try rfl

/-- `importance`'s stage: the proposal at unit weight, the density estimate as
the numerator, and the identity transform. -/
@[trust_claim] theorem importance_refines (sampler : context ⊢ Prob aux)
    (density : (context, aux) ⊢ Prob ℝ≥0) :
    Phrase.Refines (stageCode (.bind sampler (.ret Code.unitDraw)) density (.var .head))
      (.bind sampler (.bind density (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  stageCode_unit_refines sampler density (.var .head)

/-- `rejuvenate`'s stage, reweighted: the kernel's program at unit weight, the
numerator one, and the identity transform. Its lane keeps the incoming
weight. -/
@[trust_claim] theorem rejuvenate_refines (move : (context, current) ⊢ Prob current) :
    Phrase.Refines
      (Weighted.reweightCode
        (stageCode (.bind move (.ret Code.unitDraw)) (.ret (.nnrat 1)) (.var .head)))
      (rejuvenateLane move) := by
  show Phrase.Refines (.bind (stageCode (.bind (move.subst valueSubstitution)
      (.ret Code.unitDraw)) (.ret (.nnrat 1)) (.var .head)) (.ret Weighted.multiplyWeights)) _
  refine (bind_source_refines _ ((stageCode_unit_refines _ _ _).trans
    (bind_congr_sound _ (ret_bind_refines _ _)))).trans ?_
  refine (bind_assoc_refines _ _ _).trans (bind_congr_sound _ ((ret_bind_refines _ _).trans
    (ret_congr_refines fun pure => ?_)))
  refine ⟨Bool.and_eq_true_iff.mpr ⟨Pure.left (Pure.left pure), Pure.left (Pure.right pure)⟩,
    funext fun input => Prod.ext rfl ?_⟩
  show _ = NNReal.mul _ (base.nnrealLiteral 1)
  rw [show base.nnrealLiteral 1 = NNReal.one from NNReal.ofRat_one, NNReal.mul_one]
  try rfl

/-- `propagate`'s stage, reweighted: its lane is the sampler's reweighted
code. -/
@[trust_claim] theorem propagate_lane_refines
    (sampler : (context, current) ⊢ Prob (Ty.product next .nnreal)) :
    Phrase.Refines (Weighted.reweightCode (stageCode sampler (.ret (.nnrat 1)) (.var .head)))
      (Weighted.reweightCode sampler) := by
  show Phrase.Refines (.bind (stageCode (sampler.subst valueSubstitution) (.ret (.nnrat 1))
    (.var .head)) (.ret Weighted.multiplyWeights)) _
  exact bind_source_refines _ (propagate_refines _)

end Instances

/-! ### Laws -/

section Laws

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {aux current next : Ty} {auxType : FirstOrder aux} {currentType : FirstOrder current}
  {nextType : FirstOrder next}

/-- The facts a stage needs to be a properly weighted sampler for a target, at
every encoded parameter: its parts' interpretations, a numerator unbiased for
some mean at each parameter, and the stage equation, which weights the draw's
barycenter by that mean and pushes it through the transform onto the target. -/
@[trust_claim] def StageFacts (environment : FirstOrderContext context) (auxType : FirstOrder aux)
    (nextType : FirstOrder next) (encode : α → Env base context) {grade : Grade}
    (target : Code context grade next) (draw : context ⊢ Prob (Ty.product aux .nnreal))
    (numerator : (context, aux) ⊢ Prob ℝ≥0) (transform : (context, aux) ⊢ next) : Prop :=
  ∃ (targetMeaning : Interpretation environment nextType target)
    (drawMeaning : Interpretation environment (.product auxType .nnreal) draw)
    (numeratorMeaning :
      Interpretation (FirstOrderContext.cons auxType environment) .nnreal numerator)
    (pure : Pure transform)
    (_ : ValueMeasurable (FirstOrderContext.cons auxType environment) nextType transform pure)
    (mean : α → aux.denote base → ENNReal),
    (∀ parameter, UnbiasedEstimate (mean parameter)
      (sectionAt ⟦numeratorMeaning⟧ (encode parameter))) ∧
    ∀ parameter function, ENNRealMeasurable nextType.space function →
      lintegral (barycenter (⟦drawMeaning⟧ (encode parameter))) (fun point =>
        ENNReal.mul (mean parameter point)
          (function (transform.eval base pure (point, encode parameter)))) =
        lintegral (⟦targetMeaning⟧ (encode parameter)) function

/-- The facts a stage over the current value needs to move a population from
one target to the next: the same as `StageFacts` at every value, with the
stage equation binding the first target through the weighted barycenters. -/
@[trust_claim] def LaneStageFacts (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (auxType : FirstOrder aux) (nextType : FirstOrder next)
    (encode : α → Env base context) (first : α → Measure currentType.space)
    (second : α → Measure nextType.space)
    (draw : (context, current) ⊢ Prob (Ty.product aux .nnreal))
    (numerator : (context, current, aux) ⊢ Prob ℝ≥0)
    (transform : (context, current, aux) ⊢ next) : Prop :=
  ∃ (drawMeaning : Interpretation (FirstOrderContext.cons currentType environment)
      (.product auxType .nnreal) draw)
    (numeratorMeaning : Interpretation
      (FirstOrderContext.cons auxType (FirstOrderContext.cons currentType environment))
      .nnreal numerator)
    (pure : Pure transform)
    (_ : ValueMeasurable
      (FirstOrderContext.cons auxType (FirstOrderContext.cons currentType environment))
      nextType transform pure)
    (mean : α → current.denote base → aux.denote base → ENNReal),
    (∀ parameter value, UnbiasedEstimate (mean parameter value)
      (sectionAt ⟦numeratorMeaning⟧ (value, encode parameter))) ∧
    ∀ parameter function, ENNRealMeasurable nextType.space function →
      lintegral (first parameter) (fun value =>
        lintegral (barycenter (⟦drawMeaning⟧ (value, encode parameter))) (fun point =>
          ENNReal.mul (mean parameter value point)
            (function (transform.eval base pure (point, value, encode parameter))))) =
        lintegral (second parameter) function

/-- The stage's barycenter at an input, with the numerator unbiased there for
`mean`: the draw's barycenter weighted by `mean` and pushed through the
transform. `stageCode_law` and `stageSampler` both read it. -/
@[trust_claim] theorem stageCode_mean (auxType : FirstOrder aux)
    {draw : context ⊢ Prob (Ty.product aux .nnreal)}
    {numerator : (context, aux) ⊢ Prob ℝ≥0} {transform : (context, aux) ⊢ next}
    {pure : Pure transform}
    (drawMeaning : Interpretation environment (.product auxType .nnreal) draw)
    (numeratorMeaning :
      Interpretation (FirstOrderContext.cons auxType environment) .nnreal numerator)
    (transformMeasurable :
      ValueMeasurable (FirstOrderContext.cons auxType environment) nextType transform pure)
    {input : Env base context} {mean : aux.denote base → ENNReal}
    (unbiased : UnbiasedEstimate mean (sectionAt ⟦numeratorMeaning⟧ input))
    {function : next.denote base → ENNReal}
    (measurable : ENNRealMeasurable nextType.space function) :
    lintegral (barycenter
        (⟦stageCode_interpretation auxType drawMeaning numeratorMeaning transformMeasurable⟧
          input))
        function =
      lintegral (barycenter (⟦drawMeaning⟧ input)) (fun point =>
        ENNReal.mul (mean point) (function (transform.eval base pure (point, input)))) := by
  rw [stageCode_apply auxType _ _ _ _ measurable]
  apply lintegral_congr
  intro point
  have estimated := unbiased.mean_eq point
  rw [sectionAt_apply] at estimated
  exact congrArg (fun mean => ENNReal.mul mean _) estimated

/-- A stage over the current value gives `propagate`'s law to the sampler it
refines to. -/
@[trust_claim] theorem stageCode_law {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {draw : (context, current) ⊢ Prob (Ty.product aux .nnreal)}
    {numerator : (context, current, aux) ⊢ Prob ℝ≥0}
    {transform : (context, current, aux) ⊢ next}
    {sampler : (context, current) ⊢ Prob (Ty.product next .nnreal)}
    (refines : Phrase.Refines (stageCode draw numerator transform) sampler)
    (facts : LaneStageFacts environment currentType auxType nextType encode first second draw
      numerator transform) :
    ∃ samplerMeaning : Interpretation (FirstOrderContext.cons currentType environment)
        (.product nextType .nnreal) sampler,
      ∀ parameter, (first parameter).bind
          (barycenterKernel (sectionAt ⟦samplerMeaning⟧ (encode parameter))) =
        second parameter := by
  obtain ⟨drawMeaning, numeratorMeaning, pure, transformMeasurable, mean, unbiased, moves⟩ :=
    facts
  obtain ⟨samplerMeaning, agrees⟩ :=
    refines (stageCode_interpretation auxType drawMeaning numeratorMeaning transformMeasurable)
  refine ⟨samplerMeaning, fun parameter => ?_⟩
  refine (Measure.eq_iff_lintegral _ _).mpr fun function measurable => ?_
  rw [Measure.lintegral_bind _ _ measurable, ← moves parameter function measurable]
  apply lintegral_congr
  intro value
  rw [barycenterKernel_apply, sectionAt_apply, agrees]
  exact stageCode_mean auxType _ _ _ (unbiased parameter value) measurable

/-- A stage over the current value moves a population, through any lane its
reweighted code refines to: the move form of `stageCode_law`, which
`rejuvenate` reads with its own lane. -/
@[trust_claim] theorem stageLane_law {count : Nat} [NeZero count] {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {draw : (context, current) ⊢ Prob (Ty.product aux .nnreal)}
    {numerator : (context, current, aux) ⊢ Prob ℝ≥0}
    {transform : (context, current, aux) ⊢ next}
    {lane : (context, current × ℝ≥0) ⊢ Prob (Ty.product next .nnreal)}
    (refines : Phrase.Refines (Weighted.reweightCode (stageCode draw numerator transform)) lane)
    (facts : LaneStageFacts environment currentType auxType nextType encode first second draw
      numerator transform) :
    ∃ step : Interpretation (FirstOrderContext.cons (populationType count currentType)
        environment) (populationType count nextType) (laneProgram count lane),
      ∀ parameter, StepInvariant (churchLanes count) (churchLanes count)
        (first parameter) (second parameter) (sectionAt ⟦step⟧ (encode parameter)) := by
  obtain ⟨samplerMeaning, moves⟩ := stageCode_law (Phrase.Refines.refl _) facts
  obtain ⟨laneMeaning, agrees⟩ := refines
    (Weighted.reweightCodeInterpretation environment currentType nextType samplerMeaning)
  refine ⟨laneInterpretation environment currentType nextType count laneMeaning,
    fun parameter => ?_⟩
  have reweighted : sectionAt ⟦laneMeaning⟧ (encode parameter) =
      reweight (sectionAt ⟦samplerMeaning⟧ (encode parameter))
        (sectionAtFinite samplerMeaning.meaning.sfinite (encode parameter)) := by
    rw [← Weighted.reweightCode_apply environment currentType nextType samplerMeaning]
    apply Kernel.ext
    intro point
    rw [sectionAt_apply, sectionAt_apply, agrees]
  have marginals := laneMarginals_congr (lane_marginals environment currentType nextType count
    laneMeaning (encode parameter)) reweighted
  have moved := empirical_propagate (lanes := churchLanes count)
    (source := first parameter)
    (lane_markov environment currentType nextType count _ (encode parameter)) marginals
  rw [moves parameter] at moved
  exact moved

/-- A numerator of one is unbiased for the constant one. -/
@[trust_claim] theorem one_unbiased (environment : FirstOrderContext context) (auxType : FirstOrder aux)
    (input : Env base context) :
    UnbiasedEstimate (fun _ => ENNReal.one)
      (sectionAt ⟦Interpretation.ret (environment := FirstOrderContext.cons auxType environment)
        (.nnrat 1) (ValueMeasurable.nnrat _ 1)⟧ input) where
  probability := fun point =>
    (Interpretation.ret (environment := FirstOrderContext.cons auxType environment) (.nnrat 1)
      (ValueMeasurable.nnrat _ 1)).probability (show Env base (aux :: context) from (point, input))
  mean_eq := fun point => by
    rw [sectionAt_apply]
    show lintegral (Measure.dirac _ (base.nnrealLiteral 1)) _ = _
    rw [lintegral_dirac _ _ (finite_weight_measurable (MeasurableMap.identity weightSpace))]
    exact congrArg ENNReal.finite NNReal.ofRat_one

/-- A numerator that returns a weight is unbiased for that weight. -/
@[trust_claim] theorem value_unbiased (environment : FirstOrderContext context)
    (auxType : FirstOrder aux)
    (weight : ChurchValue (FirstOrderContext.cons auxType environment) .nnreal)
    (input : Env base context) :
    UnbiasedEstimate (fun point => ENNReal.finite (weight.eval (point, input)))
      (sectionAt ⟦Interpretation.ret weight.value weight.evidence.measurable⟧ input) where
  probability := fun point =>
    (Interpretation.ret weight.value weight.evidence.measurable).probability
      (show Env base (aux :: context) from (point, input))
  mean_eq := fun point => by
    rw [sectionAt_apply]
    show lintegral (Measure.dirac _ (weight.eval (point, input))) _ = _
    rw [lintegral_dirac _ _ (finite_weight_measurable (MeasurableMap.identity weightSpace))]

/-- `propagate`'s law in bind form gives the facts of its stage, whose
numerator is one: the stage equation is the law integrated. -/
@[trust_claim] theorem propagate_facts {encode : α → Env base context}
    {first : α → Measure currentType.space} {second : α → Measure nextType.space}
    {sampler : (context, current) ⊢ Prob (Ty.product next .nnreal)}
    (law : ∃ samplerMeaning : Interpretation (FirstOrderContext.cons currentType environment)
        (.product nextType .nnreal) sampler,
      ∀ parameter, (first parameter).bind
          (barycenterKernel (sectionAt ⟦samplerMeaning⟧ (encode parameter))) =
        second parameter) :
    LaneStageFacts environment currentType nextType nextType encode first second sampler
      (.ret (.nnrat 1)) (.var .head) := by
  obtain ⟨samplerMeaning, moves⟩ := law
  refine ⟨samplerMeaning, Interpretation.ret _ (ValueMeasurable.nnrat _ 1), nextType.total,
    ValueMeasurable.var _ .head, fun _ _ _ => ENNReal.one,
    fun parameter value => one_unbiased (FirstOrderContext.cons currentType environment) nextType
      (value, encode parameter),
    fun parameter function measurable => ?_⟩
  refine Eq.trans ?_ (congrArg (fun measure => lintegral measure function) (moves parameter))
  rw [Measure.lintegral_bind _ _ measurable]
  apply lintegral_congr
  intro value
  rw [barycenterKernel_apply, sectionAt_apply]
  apply lintegral_congr
  intro point
  exact ENNReal.one_mul _

/-- A move at unit weight is its own barycenter. -/
@[trust_claim] theorem unitStep_barycenter {move : context ⊢ Prob current}
    (moveMeaning : Interpretation environment currentType move) (input : Env base context) :
    barycenter (⟦Interpretation.unitStep environment currentType moveMeaning⟧ input) =
      ⟦moveMeaning⟧ input := by
  rw [Interpretation.unitStep_law]
  exact congrArg (fun kernel : Kernel environment.space currentType.space => kernel input)
    (barycenterKernel_unitWeight ⟦moveMeaning⟧)

/-- An invariant kernel gives the facts of its stage at unit weight: the move
is its own barycenter, and the target bound through it is the target. -/
@[trust_claim] theorem rejuvenate_facts {encoding : Encoding source environment}
    {target : context ⊢ Measure current}
    (kernel : Encoded.ChurchInvariantAnswer source environment currentType target encoding) :
    ∃ meaning : HigherOrder.FirstOrderInterpretation environment currentType target,
      LaneStageFacts environment currentType currentType currentType encoding.encode
        (fun parameter => meaning.kernel (encoding.encode parameter))
        (fun parameter => meaning.kernel (encoding.encode parameter))
        (.bind kernel.exhibit (.ret Code.unitDraw)) (.ret (.nnrat 1)) (.var .head) := by
  obtain ⟨meaning, moveKernel, ⟨_, invariant⟩, ⟨moveMeaning, moveLaw⟩⟩ := law_view kernel
  refine ⟨meaning, Interpretation.unitStep _ _ moveMeaning,
    Interpretation.ret _ (ValueMeasurable.nnrat _ 1), currentType.total,
    ValueMeasurable.var _ .head, fun _ _ _ => ENNReal.one,
    fun parameter value => one_unbiased (FirstOrderContext.cons currentType environment)
      currentType (value, encoding.encode parameter),
    fun parameter function measurable => ?_⟩
  have invariantAt : KernelInvariant (meaning.kernel (encoding.encode parameter))
      (sectionAt ⟦moveMeaning⟧ (encoding.encode parameter)) := by
    rw [moveLaw]
    have held := invariant parameter
    rw [Kernel.precomp_apply] at held
    exact held
  refine Eq.trans ?_ (congrArg (fun measure => lintegral measure function) invariantAt)
  rw [Measure.lintegral_bind _ _ measurable]
  apply lintegral_congr
  intro value
  rw [unitStep_barycenter, sectionAt_apply]
  apply lintegral_congr
  intro point
  exact ENNReal.one_mul _

/-- The sampler form: a stage with no incoming lane is a properly weighted
sampler for a target when, at every parameter, its draw's barycenter weighted by
the numerator's mean and pushed through the transform is the target. The exhibit
is `delivered`, which the stage refines to. -/
@[macro_inline, trust_claim] def stageSampler {grade : Grade} {encoding : Encoding source environment}
    {target : Code context grade next}
    {draw : context ⊢ Prob (Ty.product aux .nnreal)} {numerator : (context, aux) ⊢ Prob ℝ≥0}
    {transform : (context, aux) ⊢ next}
    (delivered : context ⊢ Prob (Ty.product next .nnreal))
    (refines : Phrase.Refines (stageCode draw numerator transform) delivered)
    (facts : StageFacts environment auxType nextType encoding.encode target draw numerator
      transform)
    (ledger : Ledger := .nil) :
    Encoded.ChurchWeightedSamplerAnswer source environment nextType target encoding where
  exhibit := delivered
  ledger := ledger
  holds := by
    obtain ⟨targetMeaning, drawMeaning, numeratorMeaning, pure, transformMeasurable, mean,
      unbiased, moves⟩ := facts
    obtain ⟨samplerMeaning, agrees⟩ :=
      refines (stageCode_interpretation auxType drawMeaning numeratorMeaning transformMeasurable)
    refine law_holds_of targetMeaning
      ⟨⟦samplerMeaning⟧.precomp encoding.encode encoding.measurable, fun parameter => ?_,
        ⟨samplerMeaning, rfl⟩⟩
    refine properlyWeighted_iff_lintegral.mpr
      ⟨samplerMeaning.probability _, fun function measurable => ?_⟩
    rw [Kernel.precomp_apply, Kernel.precomp_apply, ← lintegral_barycenter _ measurable, agrees,
      stageCode_mean auxType _ _ _ (unbiased parameter) measurable,
      ← moves parameter function measurable]

end Laws

end RePPL.Ag.Templates
