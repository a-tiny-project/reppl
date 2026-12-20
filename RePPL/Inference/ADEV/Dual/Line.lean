module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.ADEV.Requests.Parameters
public import RePPL.Inference.ADEV.Dual
meta import Trust.Claim

@[expose] public section

/-! An encoding's line dual: what the ADEV estimator needs of a typed parameter
besides its encoding (`RePPL.Inference.ADEV.Requests.Parameters`).

`ParameterEncoding.LineDual` is a Church value that builds the carrier's dual
from the encoded point and direction, and a curve of carrier values along each
line, related to that dual by ADEV's dual relation. The positive encoding has
one, built from `positiveCurve`, and products and restrictions of encodings
with one have one. `derive` finds it as a `HasLineDual` instance. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Dual.Line

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Meaning.Measurable Ch.Meaning.Space Ch.Meaning.Measurable.Substitution

/-- The kept curve is related to the point with the direction as its tangent:
its real value is the line near zero, which has the direction as its slope. -/
@[trust_claim] theorem positiveCurve_related
    (point : { value : selection.Carrier // lt zero value }) (direction : selection.Carrier)
    (side : Side := .two) :
    Relation.Related side (ty% ℝ>0) (ADEV.Requests.Parameters.positiveCurve point direction)
      (point, ⟨direction, True.intro⟩) := by
  have agree : NearZero fun step =>
    line point.val direction step =
      (ADEV.Requests.Parameters.positiveCurve point direction step).val :=
    (ADEV.Requests.Directional.DirectionalNeighborhood.positive
        (point := ⟨point.val, True.intro⟩) point.property ⟨direction, True.intro⟩).mono
      fun step inside => by
        rw [ADEV.Requests.Parameters.positiveCurve_of_positive point direction step inside]
  refine ⟨?_,
    ((line_slope point.val direction).atSide side).congr_near_zero (NearZeroOn.of_nearZero agree)⟩
  show (ADEV.Requests.Parameters.positiveCurve point direction zero).val = point.val
  rw [← agree.at_zero, line_at_zero]

/-! ### Line duals -/

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : ADEV.Requests.Directional.Euclidean ty}
  {valid : ty.denote base → Prop}

/-- How an estimator runs ADEV's generated program for an encoded parameter. A
Church value builds the carrier's dual from the encoded direction at the head
and the encoded point below it. Along every line that stays valid near a valid
point, some curve of carrier values agrees with the encoded line near zero and
is related to that dual. -/
structure _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.LineDual (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent)
    (side : Side := .two) where
  value : [carrier, tangent] ⊢ Core.dualTy carrier
  pure : Pure value
  related : ∀ (point : { point // valid point }) (direction : ty.denote base),
    NearZeroOn side (fun step => valid (euclidean.line point.val direction step)) →
      ∃ curve : selection.Carrier → carrier.denote base,
        (NearZeroOn side fun step => ∀ inside : valid (euclidean.line point.val direction step),
          curve step = encoding.point ⟨_, inside⟩) ∧
        Relation.Related side carrier curve
          (value.eval base pure (encoding.direction direction, encoding.point point, ()))

end ParameterEncoding

/-- The positive parameter's dual is the point with the direction as its
tangent. -/
@[trust_claim] noncomputable def positiveLineDual (side : Side := .two) :
    ADEV.Requests.Parameters.positiveEncoding.LineDual side where
  value := ch% point, direction ⊢ (point, direction)
  pure := rfl
  related point direction _ :=
    ⟨ADEV.Requests.Parameters.positiveCurve ⟨point.val.val, point.property⟩ direction.val,
      NearZeroOn.of_forall fun step inside =>
        ADEV.Requests.Parameters.positiveCurve_of_positive ⟨point.val.val, point.property⟩
          direction.val step inside,
      by
        simp only [phrase_eval, Var.get]; exact positiveCurve_related
          ⟨point.val.val, point.property⟩ direction.val side⟩

/-- The positive encoding's line dual carries the ambient direction unchanged as
its tangent. -/
@[trust_claim] theorem
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.positive_tangent (side : Side)
    (point : { point : (Ty.real .all).denote base // lt zero point.val })
    (direction : (Ty.real .all).denote base) :
    (positiveLineDual side).value.eval base (positiveLineDual side).pure
        (ADEV.Requests.Parameters.positiveEncoding.direction direction,
          ADEV.Requests.Parameters.positiveEncoding.point point, ()) =
      (ADEV.Requests.Parameters.positiveEncoding.point point, direction) := by
  simp only [positiveLineDual, phrase_eval, Var.get] <;> rfl

/-! ### Products of line duals -/

namespace ParameterEncoding

variable {leftTy rightTy leftCarrier rightCarrier leftTangent rightTangent : Ty}
  {leftEuclidean : ADEV.Requests.Directional.Euclidean leftTy}
  {rightEuclidean : ADEV.Requests.Directional.Euclidean rightTy}
  {leftValid : leftTy.denote base → Prop} {rightValid : rightTy.denote base → Prop}

/-- Two line duals side by side. Each coordinate's dual value reads its own
coordinate of the direction and the point, and each coordinate's curve is its
own. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.LineDual.product {side : Side}
    {left : ADEV.Requests.Parameters.ParameterEncoding leftEuclidean leftValid leftCarrier
      leftTangent}
    {right : ADEV.Requests.Parameters.ParameterEncoding rightEuclidean rightValid rightCarrier
      rightTangent}
    (leftDual : left.LineDual side) (rightDual : right.LineDual side) :
    (left.product right).LineDual side where
  value :=
    ch%
      (leftDual.value.subst (ADEV.Requests.Parameters.ParameterEncoding.firstProjections leftTangent rightTangent leftCarrier rightCarrier),
        rightDual.value.subst (ADEV.Requests.Parameters.ParameterEncoding.secondProjections leftTangent rightTangent leftCarrier rightCarrier))
  pure :=
    ValueMeasurable.both
      (subst_pure leftDual.pure _
        (ADEV.Requests.Parameters.ParameterEncoding.firstProjections_measurable left
          right).pure)
      (subst_pure rightDual.pure _
        (ADEV.Requests.Parameters.ParameterEncoding.secondProjections_measurable left
          right).pure)
  related point direction inside := by
    obtain ⟨leftCurve, leftAgree, leftRelated⟩ :=
      leftDual.related ⟨point.val.1, point.property.1⟩ direction.1
        (inside.mono fun _ valid => valid.1)
    obtain ⟨rightCurve, rightAgree, rightRelated⟩ :=
      rightDual.related ⟨point.val.2, point.property.2⟩ direction.2
        (inside.mono fun _ valid => valid.2)
    refine ⟨fun step => (leftCurve step, rightCurve step),
      (leftAgree.and rightAgree).mono fun step agree valid =>
        Prod.ext (agree.1 valid.1) (agree.2 valid.2),
      ?_, ?_⟩
    · simp only [phrase_eval]
      show Relation.Related side leftCarrier leftCurve ((leftDual.value.subst _).eval base _ _)
      rw [eval_subst_pure leftDual.pure _
          (ADEV.Requests.Parameters.ParameterEncoding.firstProjections_measurable left
            right).pure]
      simp only [Substitution.eval, Env.tabulate]
      change Relation.Related side leftCarrier leftCurve (Phrase.eval base leftDual.value _
        (Phrase.eval base (.projectFirst (.var .head)) _ _,
          Phrase.eval base (.projectFirst (.var (.tail .head))) _ _, ()))
      simp only [phrase_eval, Var.get]
      exact leftRelated
    · simp only [phrase_eval]
      show Relation.Related side rightCarrier rightCurve ((rightDual.value.subst _).eval base _ _)
      rw [eval_subst_pure rightDual.pure _
          (ADEV.Requests.Parameters.ParameterEncoding.secondProjections_measurable left
            right).pure]
      simp only [Substitution.eval, Env.tabulate]
      change Relation.Related side rightCarrier rightCurve (Phrase.eval base rightDual.value _
        (Phrase.eval base (.projectSecond (.var .head)) _ _,
          Phrase.eval base (.projectSecond (.var (.tail .head))) _ _, ()))
      simp only [phrase_eval, Var.get]
      exact rightRelated

end ParameterEncoding

/-! ### The line dual `derive` uses -/

/-- The line dual of an encoding, found by instance search. `derive` reads the
encoding off a typed directional goal and asks for this instance. -/
class _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.HasLineDual {ty carrier tangent : Ty} {euclidean : ADEV.Requests.Directional.Euclidean ty}
    {valid : ty.denote base → Prop}
    (encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent) (side : Side := .two) where
  lineDual : encoding.LineDual side

noncomputable instance {side : Side} :
    ADEV.Requests.Parameters.positiveEncoding.HasLineDual side :=
  ⟨positiveLineDual side⟩

noncomputable instance {side : Side}
    {leftTy rightTy leftCarrier rightCarrier leftTangent rightTangent : Ty}
    {leftEuclidean : ADEV.Requests.Directional.Euclidean leftTy}
    {rightEuclidean : ADEV.Requests.Directional.Euclidean rightTy}
    {leftValid : leftTy.denote base → Prop} {rightValid : rightTy.denote base → Prop}
    {left : ADEV.Requests.Parameters.ParameterEncoding leftEuclidean leftValid leftCarrier
      leftTangent}
    {right : ADEV.Requests.Parameters.ParameterEncoding rightEuclidean rightValid rightCarrier
      rightTangent}
    [leftDual : left.HasLineDual side] [rightDual : right.HasLineDual side] :
    (left.product right).HasLineDual side :=
  ⟨leftDual.lineDual.product rightDual.lineDual⟩

/-! ### Line duals on a smaller domain -/

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : ADEV.Requests.Directional.Euclidean ty}
  {valid : ty.denote base → Prop}

/-- A line dual on the smaller domain: the same value, related along the same
curve. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Inference.ADEV.Requests.Parameters.ParameterEncoding.LineDual.restrict {side : Side}
    {encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent}
    {smaller : ty.denote base → Prop} {inside : ∀ point, smaller point → valid point}
    (lineDual : encoding.LineDual side) : (encoding.restrict inside).LineDual side where
  value := lineDual.value
  pure := lineDual.pure
  related point direction near := by
    obtain ⟨curve, agree, related⟩ := lineDual.related ⟨point.val, inside _ point.property⟩
      direction (near.mono fun _ holds => inside _ holds)
    exact ⟨curve, agree.mono fun _ agrees smallerHolds => agrees (inside _ smallerHolds), related⟩

end ParameterEncoding

noncomputable instance {side : Side} {ty carrier tangent : Ty}
    {euclidean : ADEV.Requests.Directional.Euclidean ty}
    {valid smaller : ty.denote base → Prop}
    {encoding : ADEV.Requests.Parameters.ParameterEncoding euclidean valid carrier tangent}
    {inside : ∀ point, smaller point → valid point} [lineDual : encoding.HasLineDual side] :
    (encoding.restrict inside).HasLineDual side :=
  ⟨lineDual.lineDual.restrict⟩

end RePPL.Inference.ADEV.Dual.Line
