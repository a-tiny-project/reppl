import RePPL.Distributions.Normal.Polar.Geometry
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

/-- The polar transform is deterministic Church code using the derived log/root operations. -/
ch def transform (point : pointType) ⊢ Prob pointType := do
  let logarithm ← log squaredRadius
  let scale ← sqrt (-2 * logarithm / squaredRadius)
  return (point.1 * scale, point.2 * scale)

theorem logEnvironment : FirstOrderContext [.real, pointType] := ⟨.real, pointOrder, True.intro⟩

theorem scaleEnvironment : FirstOrderContext [.real, .real, pointType] :=
  ⟨.real, .real, pointOrder, True.intro⟩

ch def scaleArgument (point : pointType) (logarithm : ℝ) ⊢ ℝ :=
  -2 * logarithm / squaredRadius

@[trust_claim] theorem scaleArgument_measurable : ValueMeasurable logEnvironment .real scaleArgument rfl :=
  ValueMeasurable.realDiv
    (ValueMeasurable.realMul (ValueMeasurable.real logEnvironment (-2))
      (ValueMeasurable.var logEnvironment .head))
    (squaredRadius_measurable.rename logEnvironment (Renaming.weaken .real))

ch def scaledPoint (point : pointType) (logarithm : ℝ) (scale : ℝ) ⊢ pointType :=
  (point.1 * scale, point.2 * scale)

@[trust_claim] theorem scaledPoint_measurable : ValueMeasurable scaleEnvironment pointOrder scaledPoint rfl :=
  ValueMeasurable.pair
    (ValueMeasurable.realMul
      (ValueMeasurable.fst (leftType := .real) (rightType := .real)
        (ValueMeasurable.var scaleEnvironment (.tail (.tail .head))))
      (ValueMeasurable.var scaleEnvironment .head))
    (ValueMeasurable.realMul
      (ValueMeasurable.snd (leftType := .real) (rightType := .real)
        (ValueMeasurable.var scaleEnvironment (.tail (.tail .head))))
      (ValueMeasurable.var scaleEnvironment .head))

noncomputable def scaleMeaning : Interpretation logEnvironment pointOrder
    (.bind (.realFn .sqrt scaleArgument) (.ret scaledPoint)) :=
  (Interpretation.realFn .sqrt scaleArgument scaleArgument_measurable).bind
    (Interpretation.ret scaledPoint scaledPoint_measurable)

@[trust_claim] noncomputable def transformMeaning : Interpretation pointEnvironment pointOrder transform :=
  (Interpretation.realFn .log squaredRadius squaredRadius_measurable).bind scaleMeaning

noncomputable def factor (point : Carrier × Carrier) : Carrier :=
  realFunction .sqrt (div (mul (selection.ofRat (-2)) (realFunction .log (radius point))) (radius point))

noncomputable def transformPoint (point : Carrier × Carrier) : Carrier × Carrier :=
  (mul point.1 (factor point), mul point.2 (factor point))

@[trust_claim] theorem factor_measurable : MeasurableMap (Space.product borel borel) borel factor :=
  MeasurableMap.comp (realFunction_measurable .sqrt)
    (measurable_div
      (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat (-2)))
        (MeasurableMap.comp (realFunction_measurable .log) radius_measurable)) radius_measurable)

@[trust_claim] theorem transformPoint_measurable : MeasurableMap (Space.product borel borel)
    (Space.product borel borel) transformPoint :=
  Space.pair_measurable
    (measurable_mul (Space.first_measurable borel borel) factor_measurable)
    (measurable_mul (Space.second_measurable borel borel) factor_measurable)

/-- This source law identifies the exact polar function; its Gaussian pushforward is a separate theorem. -/
@[trust_claim] theorem transform_law (point : Carrier × Carrier) : transformMeaning.meaning.kernel (point, ()) =
    Measure.dirac (Space.product borel borel) (transformPoint point) := by
  have combined := (Interpretation.realFn_bind_apply .log squaredRadius squaredRadius_measurable
    scaleMeaning (point, ())).trans (Interpretation.realFn_bind_apply .sqrt scaleArgument
      scaleArgument_measurable (Interpretation.ret scaledPoint scaledPoint_measurable) _)
  simp only [scaleArgument, scaledPoint, squaredRadius, Phrase.weaken, Phrase.rename,
    Renaming.weaken, Phrase.eval, Var.get, Interpretation.ret, Meaning.ret,
    Kernel.deterministic, base, radius, FirstOrder.space] at combined
  exact combined

/-- Transform a successful proposal, retaining exhaustion without calling log or root. -/
def finish : [Option pointType] ⊢ Prob (Option pointType) :=
  .sumCases (.var .head) (.ret (.inl .unit))
    (.bind (transform.rename (fun boundVar => match boundVar with | .head => .head))
      (.ret (.inr (.var .head))))

theorem outcomeEnvironment : FirstOrderContext [.sum .unit pointType] :=
  ⟨.sum .unit pointOrder, True.intro⟩

theorem successEnvironment : FirstOrderContext [pointType, .sum .unit pointType] :=
  ⟨pointOrder, .sum .unit pointOrder, True.intro⟩

def transformParameters : Renaming [pointType] [pointType, .sum .unit pointType]
  | _, .head => .head

@[trust_claim] noncomputable def finishMeaning : Interpretation outcomeEnvironment (.sum .unit pointOrder) finish :=
  Interpretation.sumCases .unit pointOrder (.var .head) (ValueMeasurable.var outcomeEnvironment .head)
    (Interpretation.ret _ (ValueMeasurable.inl pointOrder
      (ValueMeasurable.unit (FirstOrderContext.cons .unit outcomeEnvironment))))
    ((transformMeaning.rename successEnvironment transformParameters).bind
      (Interpretation.ret _ (ValueMeasurable.inr .unit
        (ValueMeasurable.var (FirstOrderContext.cons pointOrder successEnvironment) .head))))

-- Stays a constructor tree: the binder mdata `ch%` leaves in the value
-- changes the cbv proofs of `zero_budget` in Tests.Polar and
-- Tests.NormalFamily.
/-- A finite polar sampler with explicit exhaustion and only Uniform randomness. -/
def sample (count : Nat) : ⊢ Prob (Option pointType) :=
  .bind (acceptedPoint count) finish

@[trust_claim] noncomputable def sampleMeaning (count : Nat) :
    Interpretation emptyEnvironment (.sum .unit pointOrder) (sample count) :=
  (acceptedPointMeaning count).bind finishMeaning

/-- Failure remains failure after the transform stage. -/
@[trust_claim] theorem finish_exhausted : finishMeaning.meaning.kernel (Sum.inl (), ()) =
    Measure.dirac (Space.sum (Space.discrete Unit) (Space.product borel borel)) (Sum.inl ()) := rfl

/-- The successful branch computes the polar transform of exactly its accepted payload. -/
@[trust_claim] theorem finish_succeeded (point : Carrier × Carrier) :
    finishMeaning.meaning.kernel (Sum.inr point, ()) =
      Measure.dirac (Space.sum (Space.discrete Unit) (Space.product borel borel))
        (Sum.inr (transformPoint point)) := by
  change ((transformMeaning.rename successEnvironment transformParameters).bind
    (Interpretation.ret _ (ValueMeasurable.inr .unit
      (ValueMeasurable.var (FirstOrderContext.cons pointOrder successEnvironment) .head)))).meaning.kernel
        (point, (Sum.inr point, ())) = _
  rw [Interpretation.bind_ret_apply, Interpretation.rename_apply]
  change (transformMeaning.meaning.kernel (point, ())).map _ _ = _
  rw [transform_law]
  exact Measure.map_dirac _ _ _

/-- Every finite polar budget is a probability source, including exhaustion outcomes. -/
@[trust_claim] theorem sample_probability (count : Nat) : Measure.IsProbability ((sampleMeaning count).meaning.kernel ()) :=
  (sampleMeaning count).probability ()

/-- Extend the deterministic transform to an outcome, preserving the failure tag. -/
noncomputable def outcomeMap : Unit ⊕ (Carrier × Carrier) → Unit ⊕ (Carrier × Carrier) :=
  Sum.map id transformPoint

@[trust_claim] theorem outcomeMap_measurable : MeasurableMap
    (Space.sum (Space.discrete Unit) (Space.product borel borel))
    (Space.sum (Space.discrete Unit) (Space.product borel borel)) outcomeMap :=
  MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit)) transformPoint_measurable

@[trust_claim] theorem finish_law (outcome : Unit ⊕ (Carrier × Carrier)) :
    finishMeaning.meaning.kernel (outcome, ()) =
      Measure.dirac (Space.sum (Space.discrete Unit) (Space.product borel borel)) (outcomeMap outcome) := by
  cases outcome with
  | inl value => cases value; exact finish_exhausted
  | inr point => exact finish_succeeded point

/-- The full bounded source pushes its accepted-or-exhausted law through the deterministic stage. -/
@[trust_claim] theorem sample_law (count : Nat) : (sampleMeaning count).meaning.kernel () =
    ((acceptedPointMeaning count).meaning.kernel ()).map outcomeMap outcomeMap_measurable := by
  apply (Meaning.bind_apply (acceptedPointMeaning count).meaning finishMeaning.meaning ()).trans
  apply Eq.trans _ (Measure.bind_deterministic _ outcomeMap outcomeMap_measurable)
  apply congrArg (Measure.bind ((acceptedPointMeaning count).meaning.kernel ()))
  apply Kernel.ext
  intro outcome
  exact finish_law outcome

private theorem mapped_failure (measure : Measure
    (Space.sum (Space.discrete Unit) (Space.product borel borel))) :
    (measure.map outcomeMap outcomeMap_measurable) (Sum.elim Set.univ (fun _ => False)) =
      measure (Sum.elim Set.univ (fun _ => False)) := by
  rw [Measure.map_apply _ _ _ (show
    (Space.sum (Space.discrete Unit) (Space.product borel borel)).Measurable
      (Sum.elim Set.univ (fun _ => False)) from ⟨(Space.discrete Unit).univ, (Space.product borel borel).empty⟩)]
  apply congrArg measure
  funext outcome
  cases outcome <;> rfl

/-- Transforming accepted points neither hides exhaustion nor changes its probability. -/
@[trust_claim] theorem sample_exhausted (count : Nat) :
    (sampleMeaning count).meaning.kernel () (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (Interpretation.retryWeight pointOrder attemptMeaning ()) count :=
  (congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) (Space.product borel borel)) =>
    measure (Sum.elim Set.univ (fun _ => False))) (sample_law count)).trans
      ((mapped_failure _).trans (acceptedPoint_exhausted count))

private theorem mapped_success (measure : Measure
    (Space.sum (Space.discrete Unit) (Space.product borel borel))) :
    (measure.map outcomeMap outcomeMap_measurable).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) (Space.product borel borel)) =
      (measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) (Space.product borel borel))).map
        transformPoint transformPoint_measurable := by
  apply Measure.ext
  intro region measurable
  rw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit)
      (Space.product borel borel)).image_measurable region measurable),
    Measure.map_apply _ _ _ measurable,
    Measure.comap_apply _ _ (transformPoint_measurable measurable)]
  apply congrArg measure
  apply Set.ext
  intro outcome
  cases outcome with
  | inl value => simp [Set.preimage, Set.image, outcomeMap]
  | inr point => simp [Set.preimage, Set.image, outcomeMap]

/-- The successful output submeasure is exactly the polar pushforward of accepted retry points. -/
@[trust_claim] theorem sample_accepted (count : Nat) :
    Interpretation.retryAccepted pointOrder (sampleMeaning count) () =
      (Interpretation.retryAccepted pointOrder (acceptedPointMeaning count) ()).map
        transformPoint transformPoint_measurable :=
  (congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) (Space.product borel borel)) =>
    measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) (Space.product borel borel)))
    (sample_law count)).trans (mapped_success _)

/-- Every positive finite budget has a normalizable successful output law. -/
@[trust_claim] theorem sample_success_normalizable (count : Nat) :
    Measure.IsNormalizable (Interpretation.retryAccepted pointOrder (sampleMeaning (count + 1)) ()) := by
  rw [sample_accepted]
  exact (Interpretation.retry_success_normalizable pointOrder attemptMeaning count () acceptance_positive).map
    transformPoint transformPoint_measurable

/-- Conditional successful output is the exact polar pushforward of the normalized one-attempt acceptance law.
The Gaussian identification is proved in Polar.Standard. -/
@[trust_claim] theorem sample_normalize_success (count : Nat) :
    Measure.normalize (Interpretation.retryAccepted pointOrder (sampleMeaning (count + 1)) ())
        (sample_success_normalizable count) =
      (Measure.normalize (Interpretation.retryAccepted pointOrder attemptMeaning ())
        attempt_normalizable).map
        transformPoint transformPoint_measurable := by
  have defined := Interpretation.retry_success_normalizable pointOrder attemptMeaning count () acceptance_positive
  exact (Measure.normalize_congr (sample_accepted (count + 1)) (sample_success_normalizable count)
    (defined.map transformPoint transformPoint_measurable)).trans
      ((Measure.normalize_map _ defined transformPoint transformPoint_measurable).trans
        (congrArg (fun measure : Measure (Space.product borel borel) =>
          measure.map transformPoint transformPoint_measurable)
            (Interpretation.retry_normalize_success pointOrder attemptMeaning count () acceptance_positive)))

/-- The observable failure probability is at most (15/16)^count for this concrete source. -/
@[trust_claim] theorem sample_exhaustion_bound (count : Nat) :
    ENNReal.le ((sampleMeaning count).meaning.kernel () (Sum.elim Set.univ (fun _ => False)))
      (ENNReal.pow (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) count) :=
  (sample_exhausted count).symm ▸ exhaustion_bound count

/-- The exact ideal limiting output law of accepted polar transformations. -/
@[trust_claim] noncomputable def limitingLaw : Measure (Space.product borel borel) :=
  acceptedLimit.map transformPoint transformPoint_measurable

@[trust_claim] theorem limitingLaw_probability : Measure.IsProbability limitingLaw :=
  acceptedLimit_probability.map transformPoint transformPoint_measurable

/-- Conditioning any positive-budget source on success yields the same ideal limiting law. -/
@[trust_claim] theorem sample_normalize_eq_limit (count : Nat) :
    Measure.normalize (Interpretation.retryAccepted pointOrder (sampleMeaning (count + 1)) ())
      (sample_success_normalizable count) = limitingLaw :=
  (sample_normalize_success count).trans
    (congrArg (fun measure : Measure (Space.product borel borel) =>
      measure.map transformPoint transformPoint_measurable) acceptedLimit_law.symm)

/-- The limiting output is the polar transform of normalized planar volume on the punctured disk. -/
@[trust_claim] theorem limitingLaw_volume : limitingLaw =
    (Measure.normalize (planeVolume.restrict disk) disk_normalizable).map
      transformPoint transformPoint_measurable :=
  congrArg (fun measure : Measure (Space.product borel borel) =>
    measure.map transformPoint transformPoint_measurable) acceptedLimit_volume

/-- The concrete finite source conditioned on success has the normalized-disk transform law. -/
@[trust_claim] theorem sample_normalize_volume (count : Nat) :
    Measure.normalize (Interpretation.retryAccepted pointOrder (sampleMeaning (count + 1)) ())
      (sample_success_normalizable count) =
      (Measure.normalize (planeVolume.restrict disk) disk_normalizable).map
        transformPoint transformPoint_measurable :=
  (sample_normalize_eq_limit count).trans limitingLaw_volume

end RePPL.Distributions.Normal.Polar
