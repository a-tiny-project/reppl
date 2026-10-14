import RePPL.Ag.Lanewise.Normalize
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Unrolling
import RePPL.Ag.Reflection.Joint
import RePPL.Ch.HigherOrder.Evidence
import RePPL.Ch.HigherOrder.DerivedRead
import Trust.Claim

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

The law needs the product certificate in `RePPL/Ag/Continuous/Vmap.lean`, so it
lives beside the lanewise rules rather than in `RePPL/Ch/Semantics`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Lanewise

open Problib.Measure Problib.Measure.Real Problib.Real
open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Continuous

/-! ### The joint weight as Church code -/

section Code

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

/-- Inside a tabulation over the lanes, read the lane's entry of `values` for
the body's argument, and every other variable in place. -/
def fuseEntry (values : context ⊢ argument^shape) :
    RePPL.Ch.Substitution (argument :: context) (.index shape :: .tensor shape ty :: context) :=
  fun boundVar =>
    match boundVar with
    | .head => .tensorIndex ((values.rename (Renaming.weaken (.tensor shape ty))).rename
        (Renaming.weaken (.index shape))) (.var .head)
    | .tail inner => .var (.tail (.tail inner))

/-- Read a lane's factor inside a tabulation over the lanes: the lane's draw
from the tensor beneath the lane, then the lane's entry of `values` and every
other variable through `fuseEntry`. -/
def fuseSubstitution (values : context ⊢ argument^shape) :
    RePPL.Ch.Substitution (ty :: argument :: context) (.index shape :: .tensor shape ty :: context) :=
  fun boundVar =>
    match boundVar with
    | .head => .tensorIndex (.var (.tail .head)) (.var .head)
    | .tail inner => fuseEntry values inner

/-- The joint weight of a plate's observations: the product, over the lanes, of
the factor read at the lane's draw and entry. -/
def jointFactor (values : context ⊢ argument^shape) (factor : Val (ty :: argument :: context) .nnreal) :
    Val (.tensor shape ty :: context) .nnreal :=
  .reduce .prod .nnreal (.tabulate (factor.subst (fuseSubstitution values)))

/-- A lane that scores its own factor and keeps its draw. -/
def scoredLane {grade : Grade} (body : Code context grade ty) (factor : Val (ty :: context) .nnreal) :=
  Code.bind body (.bind (.score factor) (.ret (.var (.tail .head))))

/-- The plate scored after the `vmap`, then the continuation. -/
def scoredAfter {grade continuationGrade : Grade} {out : Ty} (values : context ⊢ argument^shape)
    (body : Code (argument :: context) grade ty) (factor : Val (ty :: argument :: context) .nnreal)
    (continuation : Code (.unit :: .tensor shape ty :: context) continuationGrade out) :=
  Code.bind (.vmap values body) (.bind (.score (jointFactor values factor)) continuation)

end Code

/-! ### Reading the joint weight -/

section Evaluation

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context}

theorem fuseSubstitution_pure (environment : FirstOrderContext context) (result : FirstOrder ty)
    {values : context ⊢ argument^shape} (valuesPure : Pure values) :
    ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Pure (fuseSubstitution (shape := shape) values boundVar)
  | _, .head => Bool.and_eq_true_iff.mpr
      ⟨(FirstOrder.tensor shape result).total, (FirstOrder.index shape).total⟩
  | _, .tail .head => Bool.and_eq_true_iff.mpr
      ⟨((values.rename _).admitted_rename _).trans ((values.admitted_rename _).trans valuesPure),
        (FirstOrder.index shape).total⟩
  | _, .tail (.tail boundVar) => (environment.lookup boundVar).total

theorem fuseSubstitution_measurable (argumentType : FirstOrder argument) (result : FirstOrder ty)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure) :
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
          (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape result) environment)) (.tail .head))
          (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
            (FirstOrderContext.cons (.tensor shape result) environment)) .head)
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
              (ValueMeasurable.var (FirstOrderContext.cons (.index shape)
                (FirstOrderContext.cons (.tensor shape result) environment)) .head)
        | tail inner =>
            exact ValueMeasurable.var (FirstOrderContext.cons (.index shape)
              (FirstOrderContext.cons (.tensor shape result) environment)) (.tail (.tail inner))

theorem fuseSubstitution_eval (values : context ⊢ argument^shape) (valuesPure : Pure values)
    (images : ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Pure (fuseSubstitution (shape := shape) values boundVar))
    (index : Shape.Index shape) (table : Shape.Index shape → ty.denote base)
    (input : Env base context) :
    RePPL.Ch.Substitution.eval base (fuseSubstitution values) images (index, table, input) =
      (table index, values.eval base valuesPure input index, input) := by
  apply Env.ext
  intro replacement boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail inner =>
      cases inner with
      | head =>
          change ((values.rename (Renaming.weaken (.tensor shape ty))).rename
            (Renaming.weaken (.index shape))).eval base _
              ((index, table, input) : Env base (.index shape :: .tensor shape ty :: context))
              index = _
          rw [Phrase.eval_rename, Phrase.eval_rename]
          simp only [JDen.comap, Renaming.eval_weaken]
          rfl
      | tail _ => rfl

theorem jointFactor_measurable (argumentType : FirstOrder argument) (result : FirstOrder ty)
    {values : context ⊢ argument^shape} {valuesPure : Pure values}
    (valuesMeasurable : ValueMeasurable environment (.tensor shape argumentType) values valuesPure)
    {factor : Val (ty :: argument :: context) .nnreal} {factorPure : Pure factor}
    (factorMeasurable : ValueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons argumentType environment)) .nnreal
      factor factorPure) :
    ∃ pure : Pure (jointFactor values factor),
      ValueMeasurable (FirstOrderContext.cons (.tensor shape result) environment) .nnreal
        (jointFactor values factor) pure :=
  let reading := fuseSubstitution_measurable argumentType result valuesMeasurable
  ⟨_, ValueMeasurable.reduce .prod .nnreal (ValueMeasurable.tabulate (elementType := .nnreal)
    (ValueMeasurable.subst factorMeasurable _ reading.pure reading.measurable))⟩

/-- The joint weight, read in the extended reals, is the product of the lanes'
factors at their draws and entries. -/
@[trust_claim] theorem jointFactor_eval (values : context ⊢ argument^shape) (valuesPure : Pure values)
    (factor : Val (ty :: argument :: context) .nnreal) (factorPure : Pure factor)
    (images : ∀ {replacement : Ty} (boundVar : Var (ty :: argument :: context) replacement),
      Pure (fuseSubstitution (shape := shape) values boundVar))
    (pure : Pure (jointFactor values factor)) (table : Shape.Index shape → ty.denote base)
    (input : Env base context) :
    ENNReal.finite ((jointFactor values factor).eval base pure (table, input)) =
      Shape.fold ENNReal.mul ENNReal.one (fun index => ENNReal.finite
        (factor.eval base factorPure (table index, values.eval base valuesPure input index, input))) := by
  have entry : Pure (factor.subst (fuseSubstitution values)) := pure
  change ENNReal.finite ((Shape.enumerate shape).foldr (fun index total => base.nnrealMul
    ((factor.subst (fuseSubstitution values)).eval base entry (index, table, input)) total)
      (base.nnrealLiteral 1)) = _
  rw [finite_fold]
  unfold Shape.fold
  apply congrArg (fun step => List.foldr step ENNReal.one (Shape.enumerate shape))
  funext index total
  rw [eval_subst_pure factorPure _ images, fuseSubstitution_eval values valuesPure images]

end Evaluation

/-! ### The fusion law -/

section Law

open RePPL.Ch.HigherOrder (FirstOrderInterpretation Interpretable)
open RePPL.Ch.HigherOrder.FirstOrderInterpretation (kernel_bind_apply kernel_score_apply
  kernel_ret_eval kernel_vmap_apply kernel_normalize_apply kernel_isProbability
  kernel_bind_score_ret_apply)

variable {context : Ctx} {shape : Shape} {argument ty out : Ty}
  {environment : FirstOrderContext context} {result : FirstOrder ty} {outType : FirstOrder out}

/-- The lanes of a first-order `vmap`: its body's kernel at each entry. -/
private noncomputable def entries {grade : Grade} (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values) {body : Code (argument :: context) grade ty}
    (meaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result body) :
    Shape.Index shape → GradedKernel environment.space result.space grade := fun index =>
  meaning.graded.precomp (fun input => (values.eval base valuesPure input index, input))
    (HigherOrder.FirstOrderInterpretation.entry_measurable argumentType valuesPure index)

/-- Scoring every lane by its own factor reweights the `vmap` by the joint
weight. -/
@[trust_claim] theorem vmap_scored_apply {grade : Grade} (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : Code (argument :: context) grade ty}
    {factor : Val (ty :: argument :: context) .nnreal} (factorPure : Pure factor)
    (scored : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (scoredLane body factor)))
    (plate : FirstOrderInterpretation environment (.tensor shape result) (.vmap values body))
    (jointPure : Pure (jointFactor values factor)) (input : Env base context) :
    scored.kernel input = (plate.kernel input).withDensity
      (fun table => ENNReal.finite ((jointFactor values factor).eval base jointPure (table, input))) := by
  let lane : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
    (scoredLane body factor) := ⟨scored.interpretable.2⟩
  let bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment)
    result body := ⟨lane.interpretable.1⟩
  rw [kernel_vmap_apply argumentType scored lane valuesPure,
    kernel_vmap_apply argumentType plate bodyMeaning valuesPure]
  refine (product_withDensity_at shape (entries argumentType valuesPure bodyMeaning)
    (entries argumentType valuesPure lane)
    (fun index sampled => ENNReal.finite
      (factor.eval base factorPure (sampled, values.eval base valuesPure input index, input)))
    (fun index => (ValueMeasurable.weight (HigherOrder.valueMeasurable
      (FirstOrderContext.cons result (FirstOrderContext.cons argumentType environment)) .nnreal
      factor factorPure)).comp (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space _ (values.eval base valuesPure input index, input))))
    input fun index => kernel_bind_score_ret_apply lane bodyMeaning factorPure _).trans ?_
  exact congrArg _ (funext fun table =>
    (jointFactor_eval values valuesPure factor factorPure
      (fuseSubstitution_pure environment result valuesPure) jointPure table input).symm)

/-- The fusion law: scoring a plate after its `vmap` by the product of per-lane
factors, then continuing, has the kernel of scoring each lane by its own factor
inside the `vmap`, then continuing. -/
@[trust_claim] theorem fusion {grade continuationGrade : Grade} (argumentType : FirstOrder argument)
    (result : FirstOrder ty)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : Code (argument :: context) grade ty}
    {factor : Val (ty :: argument :: context) .nnreal} (factorPure : Pure factor)
    {continuation : Code (.unit :: .tensor shape ty :: context) continuationGrade out}
    (after : FirstOrderInterpretation environment outType
      (scoredAfter values body factor continuation))
    (fused : FirstOrderInterpretation environment outType
      (.bind (.vmap values (scoredLane body factor)) (.bind (.ret .unit) continuation))) :
    after.kernel = fused.kernel := by
  obtain ⟨jointPure, jointMeasurable⟩ := jointFactor_measurable argumentType result
    (HigherOrder.valueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (HigherOrder.valueMeasurable _ .nnreal factor factorPure)
  apply Kernel.ext
  intro input
  rw [show after.kernel input = _ from kernel_bind_apply (.tensor shape result) after input,
    kernel_bind_apply (.tensor shape result) fused input,
    vmap_scored_apply (result := result) argumentType valuesPure factorPure ⟨fused.interpretable.1⟩
      ⟨after.interpretable.1⟩ jointPure input]
  apply Measure.ext
  intro set setMeasurable
  rw [Measure.bind_apply _ _ setMeasurable, Measure.bind_apply _ _ setMeasurable,
    lintegral_withDensity _ (jointMeasurable.weight.comp (Space.pair_measurable
      (MeasurableMap.identity _) (MeasurableMap.constant _ environment.space input)))
      (Kernel.measurable _ setMeasurable)]
  apply lintegral_congr
  intro table
  rw [Kernel.precomp_apply, Kernel.precomp_apply,
    kernel_bind_apply FirstOrder.unit ⟨after.interpretable.2⟩ (table, input),
    kernel_bind_apply FirstOrder.unit ⟨fused.interpretable.2⟩ (table, input),
    kernel_score_apply _ jointPure, kernel_ret_eval (value := Phrase.unit) rfl, Measure.smul_bind, Measure.dirac_bind,
    Measure.dirac_bind, Kernel.precomp_apply, Kernel.precomp_apply,
    Measure.smul_apply_measurable _ _ setMeasurable]
  rfl

/-! ### Normalizing a plate scored lane by lane -/

/-- A probability lane scored by a factor that is positive and bounded has
positive finite mass at every input: at most the bound, and positive because
the lane's law charges every draw with a positive weight. -/
@[trust_claim] theorem scoredLane_ready {lane : Ctx} {laneEnvironment : FirstOrderContext lane}
    {body : Code lane .prob ty} {factor : Val (ty :: lane) .nnreal}
    (scored : FirstOrderInterpretation laneEnvironment result (scoredLane body factor))
    (factorPure : Pure factor) (bound : NNReal)
    (bounded : ∀ sampled input, ENNReal.le
      (ENNReal.finite (factor.eval base factorPure (sampled, input))) (ENNReal.finite bound))
    (positive : ∀ sampled input, factor.eval base factorPure (sampled, input) ≠ NNReal.zero)
    (input : Env base lane) :
    Measure.IsNormalizable (scored.kernel input) := by
  have weightMeasurable : ENNRealMeasurable result.space
      (fun sampled => ENNReal.finite (factor.eval base factorPure (sampled, input))) :=
    (ValueMeasurable.weight (HigherOrder.valueMeasurable
      (FirstOrderContext.cons result laneEnvironment) .nnreal factor factorPure)).comp
      (Space.pair_measurable (MeasurableMap.identity result.space)
        (MeasurableMap.constant result.space _ input))
  have total : (⟨scored.interpretable.1⟩ : FirstOrderInterpretation laneEnvironment result body).kernel
      input Set.univ = ENNReal.one :=
    (kernel_isProbability _ input).univ_eq_one
  rw [show scored.kernel input = _ from
    kernel_bind_score_ret_apply scored ⟨scored.interpretable.1⟩ factorPure input]
  refine ⟨⟨?_⟩, ?_⟩
  · rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ]
    refine ENNReal.finite_of_le (lintegral_mono _ (fun sampled => bounded sampled input)) ?_
    rw [lintegral_const, total, ENNReal.mul_one]
    exact ENNReal.finite_iff_ne_top.mpr fun top => nomatch top
  · rw [Measure.withDensity_apply _ _ (Space.univ _), Measure.restrict_univ]
    refine ENNReal.zero_lt_iff_ne_zero.mp (lintegral_positive _ (region := Set.univ) ?_
      weightMeasurable fun sampled _ => ENNReal.zero_lt_iff_ne_zero.mpr fun zero =>
        positive sampled input (ENNReal.finite_injective zero))
    rw [total]
    exact ENNReal.zero_lt_iff_ne_zero.mpr ENNReal.one_ne_zero

/-- Normalizing a plate whose observations score after the `vmap`, returning
the draws, is the `vmap` of the normalized scored lane, when each scored lane
has positive finite mass everywhere. Both normalizations are interpreted, and
every first-order interpretation of the one has the kernel of every
first-order interpretation of the other. -/
@[trust_claim] theorem normalize_fused (argumentType : FirstOrder argument)
    {values : context ⊢ argument^shape} (valuesPure : Pure values)
    {body : (context, argument) ⊢ Prob ty}
    {factor : Val (ty :: argument :: context) .nnreal} (factorPure : Pure factor)
    (lane : FirstOrderInterpretation (FirstOrderContext.cons argumentType environment) result
      (scoredLane body factor))
    (ready : ∀ input, Measure.IsNormalizable (lane.kernel input)) :
    Interpretable (.normalize (scoredAfter values body factor (.ret (.var (.tail .head))))) ∧
      Interpretable (.vmap values (.normalize (scoredLane body factor))) ∧
      ∀ (normalized : FirstOrderInterpretation environment (.tensor shape result)
          (.normalize (scoredAfter values body factor (.ret (.var (.tail .head))))))
        (posterior : FirstOrderInterpretation environment (.tensor shape result)
          (.vmap values (.normalize (scoredLane body factor)))),
        normalized.kernel = posterior.kernel := by
  obtain ⟨jointPure, _⟩ := jointFactor_measurable argumentType result
    (HigherOrder.valueMeasurable environment (.tensor shape argumentType) values valuesPure)
    (HigherOrder.valueMeasurable _ .nnreal factor factorPure)
  let scored : FirstOrderInterpretation environment (.tensor shape result)
      (.vmap values (scoredLane body factor)) :=
    ⟨⟨Interpretable.of_pure valuesPure, lane.interpretable⟩⟩
  let after : FirstOrderInterpretation environment (.tensor shape result)
      (scoredAfter values body factor (.ret (.var (.tail .head)))) :=
    ⟨⟨⟨Interpretable.of_pure valuesPure, lane.interpretable.1⟩,
      (Interpretable.of_pure jointPure : Interpretable (jointFactor values factor)),
      (Interpretable.of_pure (FirstOrder.tensor shape result).total :
        Interpretable (.var (.tail .head) : Val (.unit :: .tensor shape ty :: context) _))⟩⟩
  have same : ∀ input, after.kernel input = scored.kernel input := fun input =>
    (kernel_bind_score_ret_apply after ⟨after.interpretable.1⟩ jointPure input).trans
      (vmap_scored_apply (result := result) argumentType valuesPure factorPure scored
        ⟨after.interpretable.1⟩ jointPure input).symm
  have scoredReady : ∀ input, Measure.IsNormalizable (scored.kernel input) := fun input => by
    rw [kernel_vmap_apply argumentType scored lane valuesPure]
    exact product_normalizable_at shape (entries argumentType valuesPure lane) input
      fun _ => ready _
  let posteriorLane := lane.normalize ready
  refine ⟨(after.normalize fun input => same input ▸ scoredReady input).interpretable,
    ⟨Interpretable.of_pure valuesPure, posteriorLane.interpretable⟩,
    fun normalized posterior => Kernel.ext fun input => ?_⟩
  refine (kernel_normalize_apply normalized after input).trans
    ((Measure.normalize_congr ((same input).trans
      (kernel_vmap_apply argumentType scored lane valuesPure input)) _
      (product_normalizable_at shape (entries argumentType valuesPure lane) input
        fun _ => ready _)).trans ?_)
  rw [kernel_vmap_apply argumentType posterior posteriorLane valuesPure]
  exact product_normalize_at shape (entries argumentType valuesPure lane)
    (entries argumentType valuesPure posteriorLane) input (fun _ => ready _)
    (fun _ => kernel_normalize_apply posteriorLane lane _) _

end Law

end RePPL.Ag.Lanewise
