module
import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Weighted.Lanewise.Normalize
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Measure.Integral.Density.Finite
public import RePPL.Inference.Exact.Presentation.Joint
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Ch.Meaning.Reading.DerivedRead
public import RePPL.Ch.Meaning.FirstOrder.Weight
public import Probability.QuasiBorel.SFinite.Weight
meta import Trust.Claim

@[expose] public section

/-! # Moving per-lane factors into the lanes

A plate's observations often score after the `vmap`, with one factor per lane:
    ys ← vmap values body;  score (∏ᵢ factor(ysᵢ, valuesᵢ));  K ys

The lanes are independent and the weight is a product over them, so each lane
can score its own factor instead:
    ys ← vmap values (y ← body; score (factor(y, x)); return y);  K ys

`fusion` proves that every first-order interpretation of the one program has
the kernel of every first-order interpretation of the other. It is a law that a
template applies, and it needs nothing of the factor beyond purity. The joint
weight is Church code that reads each lane's draw and entry (`jointFactor`),
so the left program is written as the plate's observations are.

The proof reweights the product lane by lane (`product_withDensity_at`): lanes
each reweighted by their own factor are the product reweighted by the product
of the factors. The continuation then sees one reweighted measure on both
sides.

`normalize_fused` reads the law with the plate's own return as continuation.
Normalizing a plate whose observations score lane by lane is the `vmap` of the
normalized lane, whenever each scored lane has positive finite mass. Both
normalizations are interpreted. This is the law that lets a posterior over a
plate split into one posterior per lane. `scoredLane_ready` gives a scored
lane positive finite mass when its body is a probability program and its
factor is positive and bounded.

The law uses the product certificate in `RePPL/Inference/Density/Densities/Vmap.lean`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Lanewise.Fusion

open Density.Lanewise

open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Kernel RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.Density.Densities.Vmap RePPL.Inference.Density.Kind RePPL.Inference.Density.Likelihood RePPL.Inference.Density.Range RePPL.Inference.Density.Range.Interval RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting

/-! ### The joint weight as Church code -/

section Code

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

/-- Inside a tabulation over the lanes, read the lane's entry of `values` for
the body's argument, and every other variable in place. -/
def fuseEntry (values : context ⊢ argument^shape) :
    RePPL.Ch.Syntax.Binding.Substitution (argument :: context)
      (.index shape :: .tensor shape ty :: context) :=
  fun boundVar =>
    match boundVar with
    | .head =>
        let placed := (values.rename (Renaming.weaken (.tensor shape ty))).rename
          (Renaming.weaken (.index shape))
        ch% draws, lane ⊢ placed[lane]
    | .tail inner => .var (.tail (.tail inner))

/-- Read a lane's factor inside a tabulation over the lanes: the lane's draw
from the tensor beneath the lane, then the lane's entry of `values` and every
other variable through `fuseEntry`. -/
def fuseSubstitution (values : context ⊢ argument^shape) :
    RePPL.Ch.Syntax.Binding.Substitution (ty :: argument :: context)
      (.index shape :: .tensor shape ty :: context) :=
  fun boundVar =>
    match boundVar with
    | .head => ch% draws, lane ⊢ draws[lane]
    | .tail inner => fuseEntry values inner

/-- The joint weight of a plate's observations: the product, over the lanes, of
the factor read at the lane's draw and entry. -/
def jointFactor (values : context ⊢ argument^shape)
    (factor : Val (ty :: argument :: context) (.real .nonneg)) :
    Val (.tensor shape ty :: context) (.real .nonneg) :=
  ch% product (tabulate fun (lane : Fin shape) => factor.subst (fuseSubstitution values))

/-- A lane that scores its own factor and keeps its draw. -/
def scoredLane {grade : Grade} (body : Code context grade ty)
    (factor : Val (ty :: context) (.real .nonneg)) :
    Code context (Grade.join grade (Grade.join .sfin .prob)) ty :=
  ch% do
    let value ← body
    score factor
    pure value

/-- The plate scored after the `vmap`, then the continuation. -/
def scoredAfter {grade continuationGrade : Grade} {out : Ty} (values : context ⊢ argument^shape)
    (body : Code (argument :: context) grade ty)
    (factor : Val (ty :: argument :: context) (.real .nonneg))
    (continuation : Code (.unit :: .tensor shape ty :: context) continuationGrade out) :
    Code context (Grade.join grade (Grade.join .sfin continuationGrade)) out :=
  ch% do
    let draws ← vmap values fun entry => body
    score (jointFactor values factor)
    continuation

end Code

/-! ### Reading the joint weight -/

section Evaluation

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context}

theorem fuseSubstitution_pure (environment : FirstOrderContext context) (result : FirstOrder ty)
    {values : context ⊢ argument^shape} (valuesPure : Pure values) :
    ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Pure (fuseSubstitution (shape := shape) values boundVar)
  | _, .head =>
      Bool.and_eq_true_iff.mpr
        ⟨(FirstOrder.tensor shape result).total, (FirstOrder.index shape).total⟩
  | _, .tail .head =>
      Bool.and_eq_true_iff.mpr
        ⟨((values.rename _).admitted_rename _).trans ((values.admitted_rename _).trans valuesPure),
          (FirstOrder.index shape).total⟩
  | _, .tail (.tail boundVar) => (environment.lookup boundVar).total

theorem fuseSubstitution_measurable (argumentType : FirstOrder argument) (result : FirstOrder ty)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values
      valuesPure) :
    MeasurableSubstitution
      (FirstOrderContext.cons result (FirstOrderContext.cons argumentType environment))
      (FirstOrderContext.cons (.index shape)
        (FirstOrderContext.cons (.tensor shape result) environment))
      (fuseSubstitution values) where
  pure := fuseSubstitution_pure environment result valuesPure
  measurable := fun boundVar => by
    cases boundVar with
    | head =>
        exact ValueMeasurable.tensorIndex (elementType := result)
          (ValueMeasurable.var
            (FirstOrderContext.cons (.index shape)
              (FirstOrderContext.cons (.tensor shape result) environment))
            (.tail .head))
          (ValueMeasurable.var
            (FirstOrderContext.cons (.index shape)
              (FirstOrderContext.cons (.tensor shape result) environment))
            .head)
    | tail inner =>
        cases inner with
        | head =>
            exact ValueMeasurable.tensorIndex (elementType := argumentType)
              (ValueMeasurable.rename
                (ValueMeasurable.rename valuesMeasurable
                  (FirstOrderContext.cons (.tensor shape result) environment)
                  (Renaming.weaken (.tensor shape ty)))
                (FirstOrderContext.cons (.index shape)
                  (FirstOrderContext.cons (.tensor shape result) environment))
                (Renaming.weaken (.index shape)))
              (ValueMeasurable.var
                (FirstOrderContext.cons (.index shape)
                  (FirstOrderContext.cons (.tensor shape result) environment))
                .head)
        | tail inner =>
            exact ValueMeasurable.var
              (FirstOrderContext.cons (.index shape)
                (FirstOrderContext.cons (.tensor shape result) environment))
              (.tail (.tail inner))

theorem fuseSubstitution_eval (values : context ⊢ argument^shape) (valuesPure : Pure values)
    (images : ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Pure (fuseSubstitution (shape := shape) values boundVar))
    (index : Shape.Index shape) (table : Shape.Index shape → ty.denote base)
    (input : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (fuseSubstitution values) images
        (index, table, input) = (table index, values.eval base valuesPure input index, input) := by
  apply Env.ext
  intro replacement boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      show Phrase.eval base
          (.tensorIndex (.var (.tail .head)) (.var .head) : Val
            (.index shape :: .tensor shape ty :: context) ty)
          _ (index, table, input) = _
      simp only [phrase_eval, Var.get]
  | tail inner =>
      cases inner with
      | head =>
          show Phrase.eval base
              (.tensorIndex
                ((values.rename (Renaming.weaken (.tensor shape ty))).rename
                  (Renaming.weaken (.index shape)))
                (.var .head) : Val (.index shape :: .tensor shape ty :: context) argument)
              _ (index, table, input) = _
          simp only [phrase_eval, Var.get]
          change ((values.rename (Renaming.weaken (.tensor shape ty))).rename
            (Renaming.weaken (.index shape))).eval base _
              ((index, table, input) : Env base (.index shape :: .tensor shape ty :: context))
              index = _
          rw [Phrase.eval_rename, Phrase.eval_rename]
          simp only [JDen.comap, Renaming.eval_weaken]
      | tail inner =>
          show Phrase.eval base
              (.var (.tail (.tail inner)) : Val (.index shape :: .tensor shape ty :: context) _) _
              (index, table, input) = _
          simp only [phrase_eval, Var.get]

theorem jointFactor_measurable (argumentType : FirstOrder argument) (result : FirstOrder ty)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {factor : Val (ty :: argument :: context) (.real .nonneg)} {factorPure : Pure factor}
    (factorMeasurable : ValueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons argumentType environment))
      (.real .nonneg) factor factorPure) :
    ∃ pure : Pure (jointFactor values factor),
      ValueMeasurable (FirstOrderContext.cons (.tensor shape result) environment) (.real .nonneg)
        (jointFactor values factor) pure :=
  let reading := fuseSubstitution_measurable argumentType result valuesMeasurable
  ⟨_,
    ValueMeasurable.reduce .prod (.real .nonneg rfl)
      (ValueMeasurable.tabulate (elementType := (.real .nonneg))
        (ValueMeasurable.subst factorMeasurable _ reading.pure reading.measurable))⟩

/-- The joint weight, read in the extended reals, is the product of the lanes'
factors at their draws and entries. -/
@[trust_claim] theorem jointFactor_eval (values : context ⊢ argument^shape)
    (valuesPure : Pure values) (factor : Val (ty :: argument :: context) (.real .nonneg))
    (factorPure : Pure factor)
    (images : ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Pure (fuseSubstitution (shape := shape) values boundVar))
    (pure : Pure (jointFactor values factor)) (table : Shape.Index shape → ty.denote base)
    (input : Env base context) :
    ENNReal.finite ((jointFactor values factor).eval base pure (table, input)) =
      Shape.fold ENNReal.mul ENNReal.one (fun index =>
        ENNReal.finite (factor.eval base factorPure
          (table index, values.eval base valuesPure input index, input))) := by
  have entry : Pure (factor.subst (fuseSubstitution values)) := pure
  simp only [jointFactor, phrase_eval]
  change ENNReal.finite ((Shape.enumerate shape).foldr (fun index total => NNReal.mul
    ((factor.subst (fuseSubstitution values)).eval base entry (index, table, input)) total)
      (NNReal.ofRat 1 (by decide))) = _
  refine (Product.finite_fold
      (fun index => (factor.subst (fuseSubstitution values)).eval base entry (index, table, input))
      _).trans
    ?_
  unfold Shape.fold
  apply congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
  funext index total
  rw [eval_subst_pure factorPure _ images, fuseSubstitution_eval values valuesPure images]

end Evaluation

/-! ### The fusion law -/

section Law

open Meaning (Safe)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Meaning.Safe.FirstOrder.FirstOrderInterpretation (kernel_bind_apply kernel_score_apply
  kernel_ret_eval kernel_vmap_apply kernel_isProbability
  kernel_bind_score_ret_apply kernel_promoteNormalizeOk_apply)

variable {context : Ctx} {shape : Shape} {argument ty out : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty} {outType : FirstOrder out}

/-- The lanes of a safe `vmap`: its body's kernel at each entry. -/
private noncomputable def entries {grade : Grade} (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    (valuesSafe : Safe values Set.univ) {body : Code (argument :: context) grade ty}
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body) : Shape.Index shape → GradedKernel environment.space result.space grade :=
  fun index =>
    meaning.graded.precomp (fun input => (values.eval base valuesPure input index, input))
      (FirstOrderInterpretation.entry_measurable argumentType valuesPure valuesSafe index)

/-- The safe reading of a lane's tail: score the factor, then return the draw. -/
theorem scoreTail {lane : Ctx} (laneEnvironment : FirstOrderContext lane)
    {factor : Val (ty :: lane) (.real .nonneg)} (factorPure : Pure factor) :
    FirstOrderInterpretation (FirstOrderContext.cons result laneEnvironment) result
      (.bind (.score factor) (.ret (.var (.tail .head)))) :=
  (⟨Safe.score (Safe.of_pure factorPure (region := Set.univ))⟩ : FirstOrderInterpretation
      (FirstOrderContext.cons result laneEnvironment) FirstOrder.unit (.score factor)).bind
    (FirstOrderInterpretation.ret (FirstOrder.total result))

/-- The safe reading of a scored lane, from its body's. -/
theorem scoredLaneReading {lane : Ctx} {laneEnvironment : FirstOrderContext lane} {grade : Grade}
    {body : Code lane grade ty} {factor : Val (ty :: lane) (.real .nonneg)}
    (bodyMeaning : FirstOrderInterpretation laneEnvironment result body)
    (factorPure : Pure factor) :
    FirstOrderInterpretation laneEnvironment result (scoredLane body factor) :=
  bodyMeaning.bind (scoreTail laneEnvironment factorPure)

/-- `vmap_scored_apply` at safe readings of the two `vmap`s and the two lanes. -/
@[trust_claim] theorem vmap_scored_apply {grade : Grade} (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : Code (argument :: context) grade ty}
    {factor : Val (ty :: argument :: context) (.real .nonneg)} (factorPure : Pure factor)
    (scored : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (scoredLane body factor)))
    (plate : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (jointPure : Pure (jointFactor values factor)) (input : Env base context) :
    scored.kernel input =
      (plate.kernel input).withDensity (fun table =>
        ENNReal.finite ((jointFactor values factor).eval base jointPure (table, input))) := by
  let lane := scoredLaneReading bodyMeaning factorPure
  rw [kernel_vmap_apply argumentType scored lane valuesPure,
    kernel_vmap_apply argumentType plate bodyMeaning valuesPure]
  refine (Product.product_withDensity_at shape
      (entries argumentType valuesPure (FirstOrderInterpretation.vmap_values_safe plate.safe)
        bodyMeaning)
      (entries argumentType valuesPure (FirstOrderInterpretation.vmap_values_safe scored.safe) lane)
      (fun index sampled =>
        ENNReal.finite
          (factor.eval base factorPure (sampled, values.eval base valuesPure input index, input)))
      (fun index =>
        (ValueMeasurable.weight (Meaning.Measurable.Evidence.valueMeasurable
            (FirstOrderContext.cons result (FirstOrderContext.cons argumentType environment))
            (.real .nonneg) factor factorPure)).comp
          (Space.pair_measurable (MeasurableMap.identity result.space)
            (MeasurableMap.constant result.space _
              (values.eval base valuesPure input index, input))))
      input fun index =>
        kernel_bind_score_ret_apply lane bodyMeaning
          (scoreTail (FirstOrderContext.cons argumentType environment) factorPure) factorPure
          _).trans
    ?_
  exact congrArg _
    (funext fun table =>
      (jointFactor_eval values valuesPure factor factorPure
        (fuseSubstitution_pure environment result valuesPure) jointPure table input).symm)

/-- `fusion` at safe readings of the two programs, the body and the
continuation. -/
@[trust_claim] theorem fusion {grade continuationGrade : Grade} (argumentType : FirstOrder argument)
    (result : FirstOrder ty) {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : Code (argument :: context) grade ty}
    {factor : Val (ty :: argument :: context) (.real .nonneg)} (factorPure : Pure factor)
    {continuation : Code (.unit :: .tensor shape ty :: context) continuationGrade out}
    (after : FirstOrderInterpretation environment outType
      (scoredAfter values body factor continuation))
    (fused : FirstOrderInterpretation environment outType
      (.bind (.vmap values (scoredLane body factor)) (.bind (.ret .unit) continuation)))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (continuationMeaning : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.unit
        (FirstOrderContext.cons (.tensor shape result) environment))
      outType continuation) : after.kernel = fused.kernel := by
  obtain ⟨jointPure, jointMeasurable⟩ := jointFactor_measurable argumentType result
    (Meaning.Measurable.Evidence.valueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (Meaning.Measurable.Evidence.valueMeasurable _ (.real .nonneg) factor factorPure)
  let afterScore : FirstOrderInterpretation
      (FirstOrderContext.cons (.tensor shape result) environment) FirstOrder.unit
      (.score (jointFactor values factor)) := ⟨Safe.score (Safe.of_pure jointPure Set.univ)⟩
  let afterRest := afterScore.bind continuationMeaning
  let fusedRest :=
    (FirstOrderInterpretation.ret (o := FirstOrder.unit)
        (e := FirstOrderContext.cons (.tensor shape result) environment) (value := Phrase.unit)
        rfl).bind
      continuationMeaning
  apply Kernel.ext
  intro input
  rw [show after.kernel input = _
      from kernel_bind_apply (.tensor shape result) after afterRest input,
    kernel_bind_apply (.tensor shape result) fused fusedRest input,
    vmap_scored_apply (result := result) argumentType valuesPure factorPure fused.source
      after.source bodyMeaning jointPure input]
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.bind_apply _ _ setMeasurable,
    lintegral_withDensity _
      (jointMeasurable.weight.comp (Space.pair_measurable (MeasurableMap.identity _)
        (MeasurableMap.constant _ environment.space input)))
      (Kernel.measurable _ setMeasurable)]
  apply lintegral_congr
  intro table
  rw [Kernel.precomp_apply, Kernel.precomp_apply,
    kernel_bind_apply FirstOrder.unit afterRest continuationMeaning (table, input),
    kernel_bind_apply FirstOrder.unit fusedRest continuationMeaning (table, input),
    kernel_score_apply _ jointPure, kernel_ret_eval (value := Phrase.unit) rfl, Measure.smul_bind,
    Measure.dirac_bind, Measure.dirac_bind, Kernel.precomp_apply, Kernel.precomp_apply,
    Measure.smul_apply_measurable _ _ setMeasurable]
  rfl

/-! ### Normalizing a plate scored lane by lane -/

/-- `scoredLane_ready` at a safe reading of the lane's body. -/
@[trust_claim] theorem scoredLane_ready {lane : Ctx} {laneEnvironment : FirstOrderContext lane}
    {body : Code lane .prob ty} {factor : Val (ty :: lane) (.real .nonneg)}
    (scored : FirstOrderInterpretation laneEnvironment result (scoredLane body factor))
    (bodyMeaning : FirstOrderInterpretation laneEnvironment result body) (factorPure : Pure factor)
    (bound : NNReal)
    (bounded : ∀ sampled input,
      ENNReal.le (ENNReal.finite (factor.eval base factorPure (sampled, input)))
        (ENNReal.finite bound))
    (positive : ∀ sampled input, factor.eval base factorPure (sampled, input) ≠ NNReal.zero)
    (input : Env base lane) : Measure.IsNormalizable (scored.kernel input) := by
  have weightMeasurable : ENNRealMeasurable result.space
      (fun sampled => ENNReal.finite (factor.eval base factorPure (sampled, input))) :=
    (ValueMeasurable.weight (Meaning.Measurable.Evidence.valueMeasurable
        (FirstOrderContext.cons result laneEnvironment) (.real .nonneg) factor factorPure)).comp
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space _ input))
  have total : bodyMeaning.kernel input Set.univ = ENNReal.one :=
    (kernel_isProbability _ input).univ_eq_one
  rw [show scored.kernel input = _
      from kernel_bind_score_ret_apply scored bodyMeaning (scoreTail laneEnvironment factorPure)
        factorPure input]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ]
    refine ENNReal.finite_of_le (lintegral_mono _ (fun sampled => bounded sampled input)) ?_
    rw [lintegral_const, total, ENNReal.mul_one]
    exact ENNReal.finite_iff_ne_top.mpr fun top => nomatch top
  · rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ]
    refine ENNReal.zero_lt_iff_ne_zero.mp (lintegral_positive _ (region := Set.univ) ?_
      weightMeasurable fun sampled _ =>
        ENNReal.zero_lt_iff_ne_zero.mpr fun zero =>
          positive sampled input (ENNReal.finite_injective zero))
    rw [total]
    exact ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero

/-- When each scored lane has positive finite mass everywhere, so has the plate
scored after its `vmap`, at every safe reading of it. -/
@[trust_claim] theorem scoredAfter_ready (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : (context, argument) ⊢ Prob ty}
    {factor : Val (ty :: argument :: context) (.real .nonneg)} (factorPure : Pure factor)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (ready : ∀ input,
      Measure.IsNormalizable ((scoredLaneReading bodyMeaning factorPure).kernel input))
    (after : FirstOrderInterpretation environment (.tensor shape result)
      (scoredAfter values body factor (.ret (.var (.tail .head)))))
    (input : Env base context) : Measure.IsNormalizable (after.kernel input) := by
  obtain ⟨jointPure, _⟩ := jointFactor_measurable argumentType result
    (Meaning.Measurable.Evidence.valueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (Meaning.Measurable.Evidence.valueMeasurable _ (.real .nonneg) factor factorPure)
  have valuesSafe : Safe values Set.univ := Safe.of_pure valuesPure Set.univ
  let lane := scoredLaneReading bodyMeaning factorPure
  let scored : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (scoredLane body factor)) := Product.vmapReading argumentType valuesSafe lane
  let plate : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body) :=
    Product.vmapReading argumentType valuesSafe bodyMeaning
  have same : after.kernel input = scored.kernel input :=
    (kernel_bind_score_ret_apply after plate
        (scoreTail (result := .tensor shape result) environment jointPure) jointPure input).trans
      (vmap_scored_apply (result := result) argumentType valuesPure factorPure scored plate
        bodyMeaning jointPure input).symm
  have scoredReady : Measure.IsNormalizable (scored.kernel input) := by
    rw [kernel_vmap_apply argumentType scored lane valuesPure]
    exact Product.product_normalizable_at shape (entries argumentType valuesPure valuesSafe lane)
      input fun _ => ready _
  exact same ▸ scoredReady

/-- The two sides of `normalize_fused` are safe everywhere when each scored lane
has positive finite mass everywhere. -/
@[trust_claim] theorem normalize_fused_safe (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : (context, argument) ⊢ Prob ty}
    {factor : Val (ty :: argument :: context) (.real .nonneg)} (factorPure : Pure factor)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (ready : ∀ input,
      Measure.IsNormalizable ((scoredLaneReading bodyMeaning factorPure).kernel input)) :
    Safe (.promote (Code.normalizeOk (scoredAfter values body factor (.ret (.var (.tail .head))))))
        Set.univ ∧
      Safe (.vmap values (.promote (Code.normalizeOk (scoredLane body factor)))) Set.univ := by
  obtain ⟨jointPure, _⟩ := jointFactor_measurable argumentType result
    (Meaning.Measurable.Evidence.valueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (Meaning.Measurable.Evidence.valueMeasurable _ (.real .nonneg) factor factorPure)
  have valuesSafe : Safe values Set.univ := Safe.of_pure valuesPure Set.univ
  let lane := scoredLaneReading bodyMeaning factorPure
  let after : FirstOrderInterpretation environment (.tensor shape result)
      (scoredAfter values body factor (.ret (.var (.tail .head)))) :=
    (Product.vmapReading argumentType valuesSafe bodyMeaning).bind
      (scoreTail (result := .tensor shape result) environment jointPure)
  exact ⟨(after.promoteNormalizeOk
      (scoredAfter_ready argumentType valuesPure factorPure bodyMeaning ready after)).safe,
    (Product.vmapReading (environment := environment) argumentType valuesSafe
      (lane.promoteNormalizeOk ready)).safe⟩

/-- `normalize_fused` over the promoted projection: projecting a plate whose
observations score after the `vmap`, returning the draws, has the kernel of
the `vmap` of the projected scored lane, at any safe readings of the two, when
each scored lane has positive finite mass everywhere. -/
@[trust_claim] theorem normalize_fused (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : (context, argument) ⊢ Prob ty}
    {factor : Val (ty :: argument :: context) (.real .nonneg)} (factorPure : Pure factor)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      body)
    (ready : ∀ input,
      Measure.IsNormalizable ((scoredLaneReading bodyMeaning factorPure).kernel input))
    (normalized : FirstOrderInterpretation environment (.tensor shape result)
      (.promote (Code.normalizeOk (scoredAfter values body factor (.ret (.var (.tail .head)))))))
    (posterior : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (.promote (Code.normalizeOk (scoredLane body factor))))) :
    normalized.kernel = posterior.kernel := by
  obtain ⟨jointPure, _⟩ := jointFactor_measurable argumentType result
    (Meaning.Measurable.Evidence.valueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (Meaning.Measurable.Evidence.valueMeasurable _ (.real .nonneg) factor factorPure)
  have valuesSafe : Safe values Set.univ := FirstOrderInterpretation.vmap_values_safe posterior.safe
  let lane := scoredLaneReading bodyMeaning factorPure
  let scored : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (scoredLane body factor)) := Product.vmapReading argumentType valuesSafe lane
  let plate : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body) :=
    Product.vmapReading argumentType valuesSafe bodyMeaning
  let after : FirstOrderInterpretation environment (.tensor shape result)
      (scoredAfter values body factor (.ret (.var (.tail .head)))) :=
    plate.bind (scoreTail (result := .tensor shape result) environment jointPure)
  have same : ∀ input, after.kernel input = scored.kernel input := fun input =>
    (kernel_bind_score_ret_apply after plate
        (scoreTail (result := .tensor shape result) environment jointPure) jointPure input).trans
      (vmap_scored_apply (result := result) argumentType valuesPure factorPure scored plate
        bodyMeaning jointPure input).symm
  let posteriorLane := lane.promoteNormalizeOk ready
  refine Kernel.ext fun input => ?_
  have afterReady :=
    scoredAfter_ready argumentType valuesPure factorPure bodyMeaning ready after input
  refine (kernel_promoteNormalizeOk_apply normalized after input afterReady).trans
    ((Measure.normalize_congr
        ((same input).trans (kernel_vmap_apply argumentType scored lane valuesPure input)) _
        (Product.product_normalizable_at shape (entries argumentType valuesPure valuesSafe lane)
          input fun _ => ready _)).trans
      ?_)
  rw [kernel_vmap_apply argumentType posterior posteriorLane valuesPure]
  exact Product.product_normalize_at shape (entries argumentType valuesPure valuesSafe lane)
    (entries argumentType valuesPure valuesSafe posteriorLane) input (fun _ => ready _)
    (fun _ => kernel_promoteNormalizeOk_apply posteriorLane lane _ (ready _)) _

end Law

section LawQBS

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning (Safe)

variable {context : Ctx} {shape : Shape} {argument ty out : Ty}

/-- `fuseSubstitution` is safe everywhere at any QBS context, argument type,
and draw type (zero `FirstOrder` premises). -/
@[trust_claim] theorem fuseSubstitution_safe {values : context ⊢ argument^shape}
    (valuesSafe : Safe values Set.univ) :
    ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Safe (fuseSubstitution (shape := shape) values boundVar) Set.univ
  | _, .head => Safe.tensorIndex (Safe.var (.tail .head)) (Safe.var .head)
  | _, .tail .head =>
      Safe.tensorIndex
        (Safe.rename _ (Renaming.weaken (.index shape))
          (Safe.rename values (Renaming.weaken (.tensor shape ty)) valuesSafe))
        (Safe.var .head)
  | _, .tail (.tail inner) => Safe.var (.tail (.tail inner))

/-- `jointFactor` is safe everywhere at any QBS context, argument type, and draw
type. -/
@[trust_claim] theorem jointFactor_safe {values : context ⊢ argument^shape}
    {factor : Val (ty :: argument :: context) (.real .nonneg)}
    (valuesSafe : Safe values Set.univ) (factorSafe : Safe factor Set.univ) :
    Safe (jointFactor (shape := shape) values factor) Set.univ :=
  Safe.reduce .prod (.real .nonneg rfl)
    (Safe.tabulate (Safe.subst factor (fuseSubstitution values)
      (fuseSubstitution_safe valuesSafe) factorSafe))

/-- In QBS semantics, `jointFactor` evaluates to the product over lanes of
`factor` at each lane's draw and entry. -/
@[trust_claim] theorem jointFactor_meaning {values : context ⊢ argument^shape}
    {factor : Val (ty :: argument :: context) (.real .nonneg)}
    (valuesSafe : Safe values Set.univ) (factorSafe : Safe factor Set.univ)
    (safe : Safe (jointFactor (shape := shape) values factor) Set.univ)
    (draws : (Types.space (.tensor shape ty)).Carrier)
    (input : (Types.environment context).Carrier) :
    ENNReal.finite (Safe.Meaning.meaning (jointFactor values factor) safe (draws, input)) =
      Shape.fold ENNReal.mul ENNReal.one fun index =>
        ENNReal.finite (Safe.Meaning.meaning factor factorSafe
          (draws index, Safe.Meaning.meaning values valuesSafe input index, input)) := by
  have subSafe : ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Safe (fuseSubstitution (shape := shape) values boundVar) Set.univ :=
    fun boundVar => fuseSubstitution_safe (ty := ty) valuesSafe boundVar
  have entrySafe : Safe (factor.subst (fuseSubstitution values)) Set.univ :=
    Safe.subst factor (fuseSubstitution values) subSafe factorSafe
  have tabSafe : Safe (.tabulate (factor.subst (fuseSubstitution values))) Set.univ :=
    Safe.tabulate entrySafe
  unfold jointFactor
  rw [Safe.Values.reduce_apply .prod (.real .nonneg rfl) _ safe tabSafe (draws, input)]
  refine (Product.finite_fold _ (Shape.enumerate shape)).trans ?_
  unfold Shape.fold
  apply congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
  funext index total
  rw [Safe.Values.tabulate_apply _ tabSafe entrySafe (draws, input) index]
  have entryEq : Safe.Meaning.meaning (factor.subst (fuseSubstitution values)) entrySafe
        (index, draws, input) =
      Safe.Meaning.meaning factor factorSafe
        (draws index, Safe.Meaning.meaning values valuesSafe input index, input) := by
    refine Safe.Meaning.subst_at factor factorSafe (fuseSubstitution values) subSafe entrySafe
      (index, draws, input)
      (draws index, Safe.Meaning.meaning values valuesSafe input index, input) ?_
    intro _ boundVar
    cases boundVar with
    | head =>
        change (Safe.Meaning.meaning
          (.tensorIndex (.var (.tail .head : Var (.index shape :: .tensor shape ty :: context)
            (.tensor shape ty))) (.var .head))
          (subSafe .head)).apply (index, draws, input) = _
        rw [Safe.Rules.tensorIndex_apply _ _ (subSafe .head) (Safe.var (.tail .head))
            (Safe.var .head) (index, draws, input),
          Safe.Values.var_apply (context := .index shape :: .tensor shape ty :: context)
            (.tail .head) (Safe.var (.tail .head)) (index, draws, input),
          Safe.Values.var_apply (context := .index shape :: .tensor shape ty :: context)
            .head (Safe.var .head) (index, draws, input)]
        rfl
    | tail inner =>
        cases inner with
        | head =>
            let ren1 : Renaming context (.tensor shape ty :: context) :=
              Renaming.weaken (.tensor shape ty)
            let ren2 : Renaming (.tensor shape ty :: context)
                (.index shape :: .tensor shape ty :: context) :=
              Renaming.weaken (.index shape)
            have w1Safe : Safe (values.rename ren1) Set.univ := Safe.rename values ren1 valuesSafe
            have w2Safe : Safe ((values.rename ren1).rename ren2) Set.univ :=
              Safe.rename (values.rename ren1) ren2 w1Safe
            change (Safe.Meaning.meaning
              (.tensorIndex ((values.rename ren1).rename ren2)
                (.var (.head : Var (.index shape :: .tensor shape ty :: context) (.index shape))))
              (subSafe (.tail .head))).apply (index, draws, input) = _
            rw [Safe.Rules.tensorIndex_apply _ _ (subSafe (.tail .head)) w2Safe
                (Safe.var .head) (index, draws, input),
              Safe.Values.var_apply (context := .index shape :: .tensor shape ty :: context)
                .head (Safe.var .head) (index, draws, input),
              Safe.Meaning.rename_at (values.rename ren1) w1Safe ren2 w2Safe (index, draws, input)
                (draws, input) (fun _ => rfl),
              Safe.Meaning.rename_at values valuesSafe ren1 w1Safe (draws, input) input
                (fun _ => rfl)]
            rfl
        | tail rest =>
            change (Safe.Meaning.meaning
              (.var (.tail (.tail rest) : Var (.index shape :: .tensor shape ty :: context) _))
              (subSafe (.tail (.tail rest)))).apply (index, draws, input) = _
            exact Safe.Values.var_apply (context := .index shape :: .tensor shape ty :: context)
              (.tail (.tail rest)) (Safe.var (.tail (.tail rest))) (index, draws, input)
  rw [entryEq]

/-- In QBS semantics, scoring `factor` after `body` and returning its draw
reweights `body`'s law by `factor` (zero `FirstOrder` premises). -/
@[trust_claim] theorem scoredLane_law {grade : Grade} {body : Code context grade ty}
    {factor : Val (ty :: context) (.real .nonneg)}
    (bodySafe : Safe body Set.univ) (factorSafe : Safe factor Set.univ)
    (safe : Safe (scoredLane body factor) Set.univ)
    (input : (Types.environment context).Carrier) :
    Monad.Laws.embed (Grade.join grade (Grade.join .sfin .prob)) (Types.space ty)
        (Safe.Meaning.meaning (scoredLane body factor) safe input) =
      SFinite.weight
        (Hom.comp Types.finiteWeight
          (Hom.comp (Safe.Meaning.meaning factor factorSafe)
            (QuasiBorel.Space.pair (Hom.identity (Types.space ty))
              (Hom.constant (Types.space ty) (Types.environment context) input))))
        (Monad.Laws.embed grade (Types.space ty) (Safe.Meaning.meaning body bodySafe input)) := by
  have tailSafe : Safe (.bind (.score factor) (.ret (.var (.tail .head)))) Set.univ :=
    Safe.Meaning.bind_safe _ _ (Safe.score factorSafe) (Safe.ret (Safe.var (.tail .head)))
  unfold scoredLane
  rw [Safe.Meaning.bind_embed_everywhere body _ safe bodySafe tailSafe input, SFinite.weight_apply]
  refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
  erw [Safe.Meaning.bind_embed_everywhere (.score factor) (.ret (.var (.tail .head))) tailSafe
      (Safe.score factorSafe) (Safe.ret (Safe.var (.tail .head))) (value, input),
    Safe.Rules.score_apply factor (Safe.score factorSafe) factorSafe (value, input),
    Primitive.scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  let retVal : Val (.unit :: ty :: context) ty := .var (.tail .head)
  change SFinite.scale (Types.space ty)
      (ENNReal.finite (Safe.Meaning.meaning factor factorSafe (value, input)),
        Monad.Laws.embed .prob (Types.space ty)
          (Safe.Meaning.meaning (.ret retVal) (Safe.ret (Safe.var (.tail .head)))
            ((), value, input))) =
    SFinite.scale (Types.space ty)
      (ENNReal.finite (Safe.Meaning.meaning factor factorSafe (value, input)),
        SFinite.pure (Types.space ty) value)
  congr 1
  rw [Safe.Rules.ret_everywhere_of retVal (Safe.ret (Safe.var (.tail .head))) (Safe.var (.tail .head))
      ((), value, input),
    Laws.embed_unit,
    Safe.Values.var_apply (context := .unit :: ty :: context) (.tail .head)
      (Safe.var (.tail .head)) ((), value, input)]
  rfl

/-- Law-level plate fusion at arbitrary QBS `context`, `argument`, and `ty`:
scoring the product of per-lane factors after `vmap` has the same QBS law as
scoring each lane's factor inside `vmap`. -/
@[trust_claim] theorem vmap_scoredAt {grade : Grade} {values : context ⊢ argument^shape}
    {body : Code (argument :: context) grade ty}
    {factor : Val (ty :: argument :: context) (.real .nonneg)}
    (valuesSafe : Safe values Set.univ) (bodySafe : Safe body Set.univ)
    (factorSafe : Safe factor Set.univ)
    (afterSafe : Safe (scoredAfter values body factor (.ret (.var (.tail .head)))) Set.univ)
    (fusedSafe : Safe (.vmap values (scoredLane body factor)) Set.univ)
    (input : (Types.environment context).Carrier) :
    Monad.Laws.embed (Grade.join grade (Grade.join .sfin .prob)) (Types.space (.tensor shape ty))
        (Safe.Meaning.meaning (scoredAfter values body factor (.ret (.var (.tail .head))))
          afterSafe input) =
      Monad.Laws.embed (Grade.join grade (Grade.join .sfin .prob)) (Types.space (.tensor shape ty))
        (Safe.Meaning.meaning (.vmap values (scoredLane body factor)) fusedSafe input) := by
  have vmapSafe : Safe (.vmap values body) Set.univ :=
    Safe.vmap valuesSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  have jfSafe : Safe (jointFactor values factor) Set.univ := jointFactor_safe valuesSafe factorSafe
  have laneSafe : Safe (scoredLane body factor) Set.univ :=
    Safe.Meaning.bind_safe _ _ bodySafe
      (Safe.Meaning.bind_safe _ _ (Safe.score factorSafe) (Safe.ret (Safe.var (.tail .head))))
  have lhsEq := scoredLane_law vmapSafe jfSafe afterSafe input
  refine lhsEq.trans ?_
  erw [Safe.Values.vmap_apply values body vmapSafe valuesSafe bodySafe input,
    Safe.Values.vmap_apply values (scoredLane body factor) fusedSafe valuesSafe laneSafe input,
    Laws.embed_map grade (Tensor.ofEntries shape ty),
    Laws.embed_map (Grade.join grade (Grade.join .sfin .prob)) (Tensor.ofEntries shape ty),
    Laws.embed_product grade shape,
    Laws.embed_product (Grade.join grade (Grade.join .sfin .prob)) shape,
    ← SFinite.weight_natural]
  let rawFactor : Shape.Index shape →
      Hom (Types.environment context) (SFinite.object (Types.space ty)) :=
    fun index => Hom.comp (Monad.Laws.embed grade (Types.space ty))
      (Tensor.vmapFactor (grade := grade) (result := ty)
        (Safe.Meaning.meaning values valuesSafe)
        (Safe.Meaning.meaning body bodySafe) index)
  let laneWeight : Shape.Index shape → Hom (Types.space ty) SFinite.weightSpace :=
    fun index => Hom.comp Types.finiteWeight
      (Hom.comp (Safe.Meaning.meaning factor factorSafe)
        (QuasiBorel.Space.pair (Hom.identity (Types.space ty))
          (Hom.constant (Types.space ty) (Types.environment (argument :: context))
            (Safe.Meaning.meaning values valuesSafe input index, input))))
  let laneKernel : Shape.Index shape → Hom (Types.space ty) (SFinite.object (Types.space ty)) :=
    fun index => Hom.comp (SFinite.scale (Types.space ty))
      (QuasiBorel.Space.pair (laneWeight index) (SFinite.unit (Types.space ty)))
  have hEach : ∀ index,
      Hom.comp (Monad.Laws.embed (Grade.join grade (Grade.join .sfin .prob)) (Types.space ty))
          (Tensor.vmapFactor (grade := Grade.join grade (Grade.join .sfin .prob)) (result := ty)
            (Safe.Meaning.meaning values valuesSafe)
            (Safe.Meaning.meaning (scoredLane body factor) laneSafe) index) input =
        Hom.comp (SFinite.extend (laneKernel index)) (rawFactor index) input := fun index =>
    (scoredLane_law bodySafe factorSafe laneSafe
      (Safe.Meaning.meaning values valuesSafe input index, input)).trans
      (SFinite.weight_apply (laneWeight index) (rawFactor index input))
  erw [Tensor.Laws.product_congr_at .sfin shape _ _ hEach,
    Meaning.Square.product_bind_shape shape rawFactor laneKernel input,
    SFinite.map_bind]
  rw [SFinite.map_bind]
  refine congrArg (SFinite.bind _) (Hom.ext fun table => ?_)
  have hShape :
      Meaning.Square.shapewise shape laneKernel table =
        SFinite.scale (QuasiBorel.Space.pi fun _ : Shape.Index shape => Types.space ty)
          (Shape.fold ENNReal.mul ENNReal.one (fun index => laneWeight index (table index)),
            SFinite.pure (QuasiBorel.Space.pi fun _ : Shape.Index shape => Types.space ty) table) := by
    unfold Meaning.Square.shapewise
    have hProdScale := Tensor.Laws.product_scale shape
      (fun index => Hom.comp (laneKernel index) (QuasiBorel.Space.project _ index))
      (fun index => Hom.comp (SFinite.unit (Types.space ty)) (QuasiBorel.Space.project _ index))
      (fun index => laneWeight index (table index)) table (fun _ => rfl)
    refine hProdScale.trans ?_
    exact congrArg (fun law => SFinite.scale _
      (Shape.fold ENNReal.mul ENNReal.one (fun index => laneWeight index (table index)), law))
      (Tensor.Laws.product_pure shape
        (fun index => QuasiBorel.Space.project (fun _ : Shape.Index shape => Types.space ty) index)
        table)
  change SFinite.map (Tensor.ofEntries shape ty)
      (SFinite.scale _ (ENNReal.finite (Safe.Meaning.meaning (jointFactor values factor) jfSafe
        (Tensor.ofEntries shape ty table, input)),
        SFinite.pure (QuasiBorel.Space.pi fun _ : Shape.Index shape => Types.space ty) table)) =
    SFinite.map (Tensor.ofEntries shape ty) (Meaning.Square.shapewise shape laneKernel table)
  rw [hShape, jointFactor_meaning valuesSafe factorSafe jfSafe (Tensor.ofEntries shape ty table) input]
  rfl

end LawQBS

end RePPL.Inference.Weighted.Lanewise.Fusion
