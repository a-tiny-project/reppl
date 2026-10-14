import RePPL.Ag.Continuous.ADEV.Dual
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Directional answers for programs whose parameter has its own carrier.

A directional request is posed over an ambient real coordinate space and a
validity predicate. `DirectionalAnswer` runs the family at the valid point
itself, so its program takes the ambient type. A program can instead take a
typed parameter, such as `ℝ>0`, whose carrier states the validity. Then every
well-typed input is valid, and a premise quantified over every input, such as
`.prob` or normalizability, holds without a promotion.

A `ParameterEncoding` says how an ambient valid point enters that program and
how an ambient direction enters its estimator. The request is unchanged: it
still asks for the derivative along every ambient line through each valid
point, negative directions included. The existing interface is the identity
encoding, and `directionalAnswerAt_identity` states that the two answers are
the same type.

`ParameterEncoding.LineDual` is what the ADEV estimator needs besides: a Church
value that builds the carrier's dual from the encoded point and direction, and
a curve of carrier values along each line, related to that dual. The positive
encoding has one, built from `positiveCurve`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open Ch Ch.Semantics

/-- How an ambient valid point enters a program with a typed parameter, and how
an ambient direction enters its estimator. The carrier is the program's
parameter type and the tangent is the estimator's direction type. -/
structure ParameterEncoding {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) (carrier tangent : Ty) where
  carrierType : FirstOrder carrier
  tangentType : FirstOrder tangent
  point : { point // valid point } → carrier.denote base
  point_measurable : MeasurableMap (euclidean.validSpace valid) carrierType.space point
  direction : ty.denote base → tangent.denote base

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}

/-- The environment of a family: the typed parameter. -/
theorem context (encoding : ParameterEncoding euclidean valid carrier tangent) :
    FirstOrderContext [carrier] :=
  ⟨encoding.carrierType, True.intro⟩

/-- The environment of an estimator: the direction at the head, the typed
parameter below it. -/
theorem estimatorContext (encoding : ParameterEncoding euclidean valid carrier tangent) :
    FirstOrderContext [tangent, carrier] :=
  ⟨encoding.tangentType, encoding.context⟩

/-- A valid point enters the family's environment as its only variable. -/
def encode (encoding : ParameterEncoding euclidean valid carrier tangent) :
    { point // valid point } → Env base [carrier] :=
  fun point => (encoding.point point, ())

@[trust_claim] theorem encode_measurable (encoding : ParameterEncoding euclidean valid carrier tangent) :
    MeasurableMap (euclidean.validSpace valid) encoding.context.space encoding.encode :=
  Space.pair_measurable encoding.point_measurable (MeasurableMap.constant _ _ ())

end ParameterEncoding

section Answer

variable {ty carrier tangent : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}

/-- Delivery as one Church estimator `v, θ ⊢ G : Prob (ℝ × ℝ)` over the typed
parameter. At every valid point and every ambient direction, run at the encoded
direction over the encoded point, it realizes the family's law there. -/
@[implicit_reducible, trust_claim] def churchDirectionalFamilyAt (encoding : ParameterEncoding euclidean valid carrier tangent) :
    Interface (EstimatorFamily valid) where
  Exhibit := [carrier, tangent] ⊢ Prob (ℝ × ℝ)
  realizes program family :=
    ∃ interpretation : Interpretation encoding.estimatorContext pair_type program,
      ∀ (point : { point // valid point }) (direction : ty.denote base),
        ⟦interpretation⟧ (encoding.direction direction, encoding.point point, ()) =
          family point direction

/-- A directional-derivative answer for a real family over a typed parameter:
the exact jet, qualified by a Church estimator that estimates it. -/
abbrev DirectionalAnswerAt (encoding : ParameterEncoding euclidean valid carrier tangent)
    {grade : Grade} (program : Code [carrier] grade (ty% ℝ)) :=
  Answer (churchLawSubject [carrier] grade (ty% ℝ))
    ((qualify (directionalRequest euclidean valid (semanticValue _))
        (churchDirectionalFamilyAt encoding) estimatesJet).pullback
      (familyView (euclidean.validSpace valid) encoding.context .real
        encoding.encode encoding.encode_measurable)) program

/-- Package the source interpretation, the directional law of its kernel, and an
estimator whose laws, at the encoded point and direction, estimate the jet. -/
@[trust_claim] noncomputable def directionalAnswerAt
    (encoding : ParameterEncoding euclidean valid carrier tangent) {grade : Grade}
    {program : Code [carrier] grade (ty% ℝ)}
    (interpretation : Interpretation encoding.context .real program)
    {jet : DirectionalJet valid}
    (law : DirectionalLaw euclidean valid
      (⟦interpretation⟧.precomp encoding.encode encoding.encode_measurable) jet)
    (estimator : [carrier, tangent] ⊢ Prob (ℝ × ℝ))
    (estimatorInterpretation : Interpretation encoding.estimatorContext pair_type estimator)
    (estimates : estimatesJet jet fun point direction =>
      ⟦estimatorInterpretation⟧ (encoding.direction direction, encoding.point point, ())) :
    DirectionalAnswerAt encoding program where
  exhibit := estimator
  ledger := .nil
  holds := law_holds_of interpretation
    ⟨_, ⟨jet, law, estimates⟩, estimatorInterpretation, fun _ _ => rfl⟩

namespace DirectionalAnswerAt

variable {encoding : ParameterEncoding euclidean valid carrier tangent} {grade : Grade}
  {program : Code [carrier] grade (ty% ℝ)}

/-- Some exact jet of an answer's target is estimated by its estimator's laws. -/
@[trust_claim] theorem qualified (answer : DirectionalAnswerAt encoding program) :
    ∃ jet : DirectionalJet valid,
      DirectionalLaw euclidean valid
        (familyView (euclidean.validSpace valid) encoding.context .real encoding.encode
          encoding.encode_measurable answer.target) jet ∧
        estimatesJet jet answer.witness :=
  (Request.pullback_sat _ _ _ _).mp answer.satisfaction

/-- The exact jet an answer's estimator estimates. -/
noncomputable def jet (answer : DirectionalAnswerAt encoding program) : DirectionalJet valid :=
  Classical.choose answer.qualified

/-- The jet is the directional law of the answer's target. -/
@[trust_claim] theorem law (answer : DirectionalAnswerAt encoding program) :
    DirectionalLaw euclidean valid
      (familyView (euclidean.validSpace valid) encoding.context .real encoding.encode
        encoding.encode_measurable answer.target) answer.jet :=
  (Classical.choose_spec answer.qualified).1

/-- The estimator's laws estimate the jet. -/
@[trust_claim] theorem estimates (answer : DirectionalAnswerAt encoding program) :
    estimatesJet answer.jet answer.witness :=
  (Classical.choose_spec answer.qualified).2

end DirectionalAnswerAt

end Answer

/-! ### The identity encoding -/

section Identity

variable {ty : Ty}

/-- The program takes the ambient type, the point is itself, and the direction
is itself. This is the encoding `DirectionalAnswer` uses. -/
def identityEncoding (euclidean : Euclidean ty) (valid : ty.denote base → Prop) :
    ParameterEncoding euclidean valid ty ty where
  carrierType := euclidean.firstOrder
  tangentType := euclidean.firstOrder
  point := Subtype.val
  point_measurable := Space.comap_map Subtype.val euclidean.firstOrder.space
  direction := fun direction => direction

/-- Under the identity encoding the typed delivery is the existing one. -/
@[trust_claim] theorem churchDirectionalFamilyAt_identity (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) :
    churchDirectionalFamilyAt (identityEncoding euclidean valid) =
      churchDirectionalFamily euclidean valid :=
  rfl

/-- Under the identity encoding the typed answer is the existing answer. -/
@[trust_claim] theorem directionalAnswerAt_identity (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :
    DirectionalAnswerAt (identityEncoding euclidean valid) program =
      DirectionalAnswer euclidean valid program :=
  rfl

/-- Under the identity encoding the typed builder is the existing builder. -/
@[trust_claim] theorem directionalAnswerAt_identity_builder (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (interpretation : Interpretation euclidean.parameter_context .real program)
    {jet : DirectionalJet valid}
    (law : DirectionalLaw euclidean valid
      (⟦interpretation⟧.precomp (encodeParameter valid)
        (encodeParameter_measurable euclidean valid)) jet)
    (estimator : [ty, ty] ⊢ Prob (ℝ × ℝ))
    (estimatorInterpretation : Interpretation euclidean.estimator_context pair_type estimator)
    (estimates : estimatesJet jet fun point direction =>
      ⟦estimatorInterpretation⟧ (direction, point.val, ())) :
    directionalAnswerAt (identityEncoding euclidean valid) interpretation law estimator
        estimatorInterpretation estimates =
      directionalAnswer euclidean valid interpretation law estimator estimatorInterpretation
        estimates :=
  rfl

end Identity

/-! ### The positive encoding -/

/-- The line through a positive point, kept positive: the line where it is
positive, and the point elsewhere. A derivative at step zero reads only a
stretch around zero, where the line is positive. -/
noncomputable def positiveCurve (point : { value : selection.Carrier // lt zero value })
    (direction : selection.Carrier) :
    selection.Carrier → { value : selection.Carrier // lt zero value } := fun step =>
  @dite _ (lt zero (line point.val direction step)) (Classical.propDecidable _)
    (fun inside => ⟨_, inside⟩) (fun _ => point)

/-- The kept curve is the line wherever the line is positive. -/
@[trust_claim] theorem positiveCurve_of_positive (point : { value : selection.Carrier // lt zero value })
    (direction step : selection.Carrier) (inside : lt zero (line point.val direction step)) :
    positiveCurve point direction step = ⟨_, inside⟩ :=
  @dite_eq_left _ (Classical.propDecidable _) inside _ _ _

/-- The kept curve is related to the point with the direction as its tangent:
its real value is the line near zero, which has the direction as its slope. -/
@[trust_claim] theorem positiveCurve_related (point : { value : selection.Carrier // lt zero value })
    (direction : selection.Carrier) (side : Side := .two) :
    ADEV.Related side (ty% ℝ>0) (positiveCurve point direction) (point, direction) := by
  have agree : NearZero fun step =>
      line point.val direction step = (positiveCurve point direction step).val :=
    (DirectionalNeighborhood.positive point.property direction).mono fun step inside => by
      rw [positiveCurve_of_positive point direction step inside]
  refine ⟨Subtype.ext ?_, ((ADEV.line_slope point.val direction).atSide side).congr_near_zero
    (NearZeroOn.of_nearZero agree)⟩
  show (positiveCurve point direction zero).val = point.val
  rw [← agree.at_zero, line_at_zero]

/-- A positive real parameter: the program takes `ℝ>0`, and its estimator takes
the ambient real direction. -/
@[trust_claim] noncomputable def positiveEncoding :
    ParameterEncoding Euclidean.real (fun point => lt zero point) (ty% ℝ>0) (ty% ℝ) where
  carrierType := .positive
  tangentType := .real
  point := fun point => point
  point_measurable := MeasurableMap.identity _
  direction := fun direction => direction

/-! ### Line duals -/

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}

/-- How an estimator runs ADEV's generated program for an encoded parameter. A
Church value builds the carrier's dual from the encoded direction at the head
and the encoded point below it. Along every line that stays valid near a valid
point, some curve of carrier values agrees with the encoded line near zero and
is related to that dual. -/
structure LineDual (encoding : ParameterEncoding euclidean valid carrier tangent)
    (side : Side := .two) where
  value : [carrier, tangent] ⊢ ADEV.dualTy carrier
  evidence : ValueEvidence encoding.estimatorContext (ADEV.dual_firstOrder encoding.carrierType)
    value
  related : ∀ (point : { point // valid point }) (direction : ty.denote base),
    NearZeroOn side (fun step => valid (euclidean.line point.val direction step)) →
      ∃ curve : selection.Carrier → carrier.denote base,
        (NearZeroOn side fun step => ∀ inside : valid (euclidean.line point.val direction step),
          curve step = encoding.point ⟨_, inside⟩) ∧
        ADEV.Related side carrier curve
          (value.eval base evidence.pure (encoding.direction direction, encoding.point point, ()))

end ParameterEncoding

/-- The positive parameter's dual is the point with the direction as its
tangent. -/
@[trust_claim] noncomputable def positiveLineDual (side : Side := .two) : positiveEncoding.LineDual side where
  value := .pair (.var (.tail .head)) (.var .head)
  evidence := ⟨_, ValueMeasurable.pair
    (ValueMeasurable.var positiveEncoding.estimatorContext (.tail .head))
    (ValueMeasurable.var positiveEncoding.estimatorContext .head)⟩
  related point direction _ :=
    ⟨positiveCurve point direction,
      NearZeroOn.of_forall fun step inside => positiveCurve_of_positive point direction step inside,
      positiveCurve_related point direction side⟩

/-! ### Products of encodings -/

/-- A map into a pulled-back space is measurable when its composite with the
pulling map is. -/
@[trust_claim] theorem measurable_into_comap {α β γ : Type} {source : Space γ} {function : α → β}
    {target : Space β} {map : γ → α}
    (measurable : MeasurableMap source target fun value => function (map value)) :
    MeasurableMap source (Space.comap function target) map := by
  intro set setMeasurable
  obtain ⟨targetSet, targetMeasurable, rfl⟩ :=
    (Space.comap_measurable_iff function target set).mp setMeasurable
  exact measurable targetMeasurable

/-- The first projection of a pair variable of first-order coordinates is
pure. -/
@[trust_claim] theorem projectFirst_pure {context : Ctx} {left right : Ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) (boundVar : Var context (ty% left × right)) :
    Pure (Phrase.projectFirst (.var boundVar)) :=
  Bool.and_eq_true_iff.mpr ⟨leftType.total,
    Bool.and_eq_true_iff.mpr ⟨rightType.total, (FirstOrder.product leftType rightType).total⟩⟩

/-- The second projection of such a variable is pure. -/
@[trust_claim] theorem projectSecond_pure {context : Ctx} {left right : Ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) (boundVar : Var context (ty% left × right)) :
    Pure (Phrase.projectSecond (.var boundVar)) :=
  Bool.and_eq_true_iff.mpr ⟨leftType.total,
    Bool.and_eq_true_iff.mpr ⟨rightType.total, (FirstOrder.product leftType rightType).total⟩⟩

namespace ParameterEncoding

variable {leftTy rightTy leftCarrier rightCarrier leftTangent rightTangent : Ty}
  {leftEuclidean : Euclidean leftTy} {rightEuclidean : Euclidean rightTy}
  {leftValid : leftTy.denote base → Prop} {rightValid : rightTy.denote base → Prop}

/-- Two encodings side by side. A pair is valid when each coordinate is, and
each coordinate of a point or a direction enters through its own encoding. -/
@[trust_claim] def product (left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent)
    (right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent) :
    ParameterEncoding (.product leftEuclidean rightEuclidean)
      (fun point => leftValid point.1 ∧ rightValid point.2)
      (ty% leftCarrier × rightCarrier) (ty% leftTangent × rightTangent) where
  carrierType := .product left.carrierType right.carrierType
  tangentType := .product left.tangentType right.tangentType
  point := fun point =>
    (left.point ⟨point.val.1, point.property.1⟩, right.point ⟨point.val.2, point.property.2⟩)
  point_measurable := Space.pair_measurable
    (MeasurableMap.comp left.point_measurable (measurable_into_comap (function := Subtype.val)
      (map := fun point : { point : (Ty.product leftTy rightTy).denote base //
          leftValid point.1 ∧ rightValid point.2 } =>
        (⟨point.val.1, point.property.1⟩ : { point // leftValid point }))
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.comap_map Subtype.val _))))
    (MeasurableMap.comp right.point_measurable (measurable_into_comap (function := Subtype.val)
      (map := fun point : { point : (Ty.product leftTy rightTy).denote base //
          leftValid point.1 ∧ rightValid point.2 } =>
        (⟨point.val.2, point.property.2⟩ : { point // rightValid point }))
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.comap_map Subtype.val _))))
  direction := fun direction => (left.direction direction.1, right.direction direction.2)

/-- The left coordinate's estimator context, read from the first projections
of a product's direction and point. -/
def firstProjections (leftTangent rightTangent leftCarrier rightCarrier : Ty) :
    Ch.Substitution [leftTangent, leftCarrier]
      [.product leftTangent rightTangent, .product leftCarrier rightCarrier]
  | _, .head => .projectFirst (.var .head)
  | _, .tail .head => .projectFirst (.var (.tail .head))

/-- The right coordinate's, read from the second projections. -/
def secondProjections (leftTangent rightTangent leftCarrier rightCarrier : Ty) :
    Ch.Substitution [rightTangent, rightCarrier]
      [.product leftTangent rightTangent, .product leftCarrier rightCarrier]
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectSecond (.var (.tail .head))

@[trust_claim] theorem firstProjections_measurable
    (left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent)
    (right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent) :
    MeasurableSubstitution left.estimatorContext (left.product right).estimatorContext
      (firstProjections leftTangent rightTangent leftCarrier rightCarrier) where
  pure := @fun ty boundVar => match ty, boundVar with
    | _, .head => projectFirst_pure left.tangentType right.tangentType _
    | _, .tail .head => projectFirst_pure left.carrierType right.carrierType _
  measurable := @fun ty boundVar => match ty, boundVar with
    | _, .head => ValueMeasurable.fst (leftType := left.tangentType)
        (rightType := right.tangentType)
        (ValueMeasurable.var (left.product right).estimatorContext .head)
    | _, .tail .head => ValueMeasurable.fst (leftType := left.carrierType)
        (rightType := right.carrierType)
        (ValueMeasurable.var (left.product right).estimatorContext (.tail .head))

@[trust_claim] theorem secondProjections_measurable
    (left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent)
    (right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent) :
    MeasurableSubstitution right.estimatorContext (left.product right).estimatorContext
      (secondProjections leftTangent rightTangent leftCarrier rightCarrier) where
  pure := @fun ty boundVar => match ty, boundVar with
    | _, .head => projectSecond_pure left.tangentType right.tangentType _
    | _, .tail .head => projectSecond_pure left.carrierType right.carrierType _
  measurable := @fun ty boundVar => match ty, boundVar with
    | _, .head => ValueMeasurable.snd (leftType := left.tangentType)
        (rightType := right.tangentType)
        (ValueMeasurable.var (left.product right).estimatorContext .head)
    | _, .tail .head => ValueMeasurable.snd (leftType := left.carrierType)
        (rightType := right.carrierType)
        (ValueMeasurable.var (left.product right).estimatorContext (.tail .head))

/-- Two line duals side by side. Each coordinate's dual value reads its own
coordinate of the direction and the point, and each coordinate's curve is its
own. -/
@[trust_claim] noncomputable def LineDual.product {side : Side}
    {left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent}
    {right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent}
    (leftDual : left.LineDual side) (rightDual : right.LineDual side) :
    (left.product right).LineDual side where
  value := .pair
    (leftDual.value.subst (firstProjections leftTangent rightTangent leftCarrier rightCarrier))
    (rightDual.value.subst (secondProjections leftTangent rightTangent leftCarrier rightCarrier))
  evidence := ⟨_, ValueMeasurable.pair
    (ValueMeasurable.subst leftDual.evidence.measurable _
      (firstProjections_measurable left right).pure
      (firstProjections_measurable left right).measurable)
    (ValueMeasurable.subst rightDual.evidence.measurable _
      (secondProjections_measurable left right).pure
      (secondProjections_measurable left right).measurable)⟩
  related point direction inside := by
    obtain ⟨leftCurve, leftAgree, leftRelated⟩ :=
      leftDual.related ⟨point.val.1, point.property.1⟩ direction.1
        (inside.mono fun _ valid => valid.1)
    obtain ⟨rightCurve, rightAgree, rightRelated⟩ :=
      rightDual.related ⟨point.val.2, point.property.2⟩ direction.2
        (inside.mono fun _ valid => valid.2)
    refine ⟨fun step => (leftCurve step, rightCurve step),
      (leftAgree.and rightAgree).mono fun step agree valid =>
        Prod.ext (agree.1 valid.1) (agree.2 valid.2), ?_, ?_⟩
    · show ADEV.Related side leftCarrier leftCurve ((leftDual.value.subst _).eval base _ _)
      rw [eval_subst_pure leftDual.evidence.pure _ (firstProjections_measurable left right).pure]
      exact leftRelated
    · show ADEV.Related side rightCarrier rightCurve ((rightDual.value.subst _).eval base _ _)
      rw [eval_subst_pure rightDual.evidence.pure _ (secondProjections_measurable left right).pure]
      exact rightRelated

end ParameterEncoding

/-! ### The line dual `derive` uses -/

/-- The line dual of an encoding, found by instance search. `derive` reads the
encoding off a typed directional goal and asks for this instance. -/
class ParameterEncoding.HasLineDual {ty carrier tangent : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop}
    (encoding : ParameterEncoding euclidean valid carrier tangent) (side : Side := .two) where
  lineDual : encoding.LineDual side

noncomputable instance {side : Side} : positiveEncoding.HasLineDual side :=
  ⟨positiveLineDual side⟩

noncomputable instance {side : Side} {leftTy rightTy leftCarrier rightCarrier leftTangent rightTangent : Ty}
    {leftEuclidean : Euclidean leftTy} {rightEuclidean : Euclidean rightTy}
    {leftValid : leftTy.denote base → Prop} {rightValid : rightTy.denote base → Prop}
    {left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent}
    {right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent}
    [leftDual : left.HasLineDual side] [rightDual : right.HasLineDual side] :
    (left.product right).HasLineDual side :=
  ⟨leftDual.lineDual.product rightDual.lineDual⟩

/-! ### An encoding on a smaller domain -/

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}

/-- An encoding read on a smaller validity predicate. Each point enters as it
did, so a request can name its own domain where an encoding's is the same set
spelled another way. -/
@[trust_claim] def restrict (encoding : ParameterEncoding euclidean valid carrier tangent)
    {smaller : ty.denote base → Prop} (inside : ∀ point, smaller point → valid point) :
    ParameterEncoding euclidean smaller carrier tangent where
  carrierType := encoding.carrierType
  tangentType := encoding.tangentType
  point := fun point => encoding.point ⟨point.val, inside _ point.property⟩
  point_measurable := MeasurableMap.comp encoding.point_measurable
    (measurable_into_comap (function := Subtype.val) (target := euclidean.firstOrder.space)
      (map := fun point : { point // smaller point } =>
        (⟨point.val, inside _ point.property⟩ : { point // valid point }))
      (Space.comap_map Subtype.val _))
  direction := encoding.direction

/-- A line dual on the smaller domain: the same value, related along the same
curve. -/
@[trust_claim] noncomputable def LineDual.restrict {side : Side} {encoding : ParameterEncoding euclidean valid carrier tangent}
    {smaller : ty.denote base → Prop} {inside : ∀ point, smaller point → valid point}
    (lineDual : encoding.LineDual side) : (encoding.restrict inside).LineDual side where
  value := lineDual.value
  evidence := lineDual.evidence
  related point direction near := by
    obtain ⟨curve, agree, related⟩ := lineDual.related ⟨point.val, inside _ point.property⟩
      direction (near.mono fun _ holds => inside _ holds)
    exact ⟨curve, agree.mono fun _ agrees smallerHolds => agrees (inside _ smallerHolds), related⟩

end ParameterEncoding

noncomputable instance {side : Side} {ty carrier tangent : Ty} {euclidean : Euclidean ty}
    {valid smaller : ty.denote base → Prop}
    {encoding : ParameterEncoding euclidean valid carrier tangent}
    {inside : ∀ point, smaller point → valid point} [lineDual : encoding.HasLineDual side] :
    (encoding.restrict inside).HasLineDual side :=
  ⟨lineDual.lineDual.restrict⟩

end RePPL.Ag.Continuous
