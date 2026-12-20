module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Ch.Meaning.Retry.Threshold

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Carrier.Space Probability Probability.Measure Probability.Real
open Probability.Real.Construction

def _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.thresholdAttempt
    {context : Core.Ctx} {result : Type.Ty} (threshold : Type.Domain.RatIn .unitInterval)
    (value : Core.Val context result) : Core.Code context .prob (.sum .unit result) :=
  ch% do
    let draw ← Core.Uniform
    return if draw < threshold then inr value else inl ()

theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_thresholdAttempt_accepted
    {context : Core.Ctx} {result : Type.Ty} {e : FirstOrderContext context} {o : FirstOrder result}
    (threshold : Type.Domain.RatIn .unitInterval) (value : Core.Val context result)
    (pure : Core.Pure value)
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.thresholdAttempt threshold value))
    (input : Core.Env Carrier.Base.base context) :
    Kernel.accepted i.kernel input Set.univ =
      ENNReal.ofReal (Dedekind.selection.ofRat threshold.val) := by
  let returned : Core.Val (.real .unitInterval :: context) (.sum .unit result) := .ite
    (.lt .unitInterval (.var .head) (.rat .unitInterval threshold))
    (.inr (value.weaken (.real .unitInterval))) (.inl .unit)
  have returnedPure : Core.Pure returned := by
    simpa only [returned, Core.Pure, Core.Phrase.admitted, Core.Phrase.weaken,
      Core.Phrase.admitted_rename, Type.Ty.total_step, o.total, Bool.true_and,
      Bool.and_true] using pure
  let body : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .unitInterval) e) (.sum .unit o) (.ret returned) :=
    ⟨Meaning.Safe.ret (Meaning.Safe.of_pure returnedPure _)⟩
  have measurable : MeasurableMap Measure.Real.unitBorel (FirstOrder.sum FirstOrder.unit o).space
      (fun point => returned.eval Carrier.Base.base returnedPure (point, input)) :=
    MeasurableMap.comp
      (Meaning.Measurable.Evidence.valueMeasurable (FirstOrderContext.cons (.real .unitInterval) e)
        (.sum .unit o) returned returnedPure)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input))
  have pushed : i.kernel input =
      Measure.Real.uniform01.map
        (fun point => returned.eval Carrier.Base.base returnedPure (point, input)) measurable :=
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval)
        returnedPure i body input measurable).trans
      (congrArg
        (fun measure =>
          measure.map (fun point => returned.eval Carrier.Base.base returnedPure (point, input))
            measurable)
        (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply
          (i.source (a := .real .unitInterval)) input))
  change (i.kernel input).comap
    (MeasurableEmbedding.inr (Space.discrete Unit) o.space) Set.univ = _
  rw [Measure.comap_apply_univ]
  refine (congrArg
      (fun measure : Measure (FirstOrder.sum FirstOrder.unit o).space =>
        measure (Set.range (Sum.inr (α := Unit) (β := result.denote Carrier.Base.base))))
      pushed).trans
    ?_
  have measurableRange : (FirstOrder.sum FirstOrder.unit o).space.Measurable
      (Set.range (Sum.inr (α := Unit) (β := result.denote Carrier.Base.base))) :=
    (MeasurableEmbedding.inr (Space.discrete Unit) o.space).range_measurable
  refine (Measure.map_apply _ _ measurable measurableRange).trans ?_
  have region : Set.preimage
        (fun point => returned.eval Carrier.Base.base returnedPure (point, input))
        (Set.range (Sum.inr (α := Unit) (β := result.denote Carrier.Base.base))) =
      fun draw : Measure.Real.UnitInterval =>
        Dedekind.lt draw.val (Dedekind.selection.ofRat threshold.val) := by
    apply Set.ext
    intro draw
    simp only [Set.preimage, returned, phrase_eval, Core.BinaryOp.eval, Core.Var.get,
      Core.LiteralForm.denote]
    by_cases below : Dedekind.lt draw.val (Dedekind.selection.ofRat threshold.val)
    · have tested : Carrier.Base.base.lt draw.val (Carrier.Base.base.rat threshold.val) = true := by
        simpa only [Carrier.Base.base, boolIndicator] using (@decide_eq_true _
          (Classical.propDecidable _) below)
      rw [tested]
      exact ⟨fun _ => below, fun _ => ⟨_, rfl⟩⟩
    · have tested : Carrier.Base.base.lt draw.val (Carrier.Base.base.rat threshold.val) =
          false := by
        simpa only [Carrier.Base.base, boolIndicator] using ((@decide_eq_false_iff_not _
            (Classical.propDecidable _)).mpr
          below)
      rw [tested]
      constructor
      · rintro ⟨_, impossible⟩
        cases impossible
      · intro less
        exact (below less).elim
  exact (congrArg Measure.Real.uniform01.toOuterMeasure.measure region).trans
    (Measure.Real.uniform01_real_initial _ (Type.Domain.holdsRat_sound threshold.property).2)

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
