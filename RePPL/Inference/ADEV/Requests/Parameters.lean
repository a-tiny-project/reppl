module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Meaning.Measurable.Substitution

public import RePPL.Inference.ADEV.Requests.Directional
meta import Trust.Claim

@[expose] public section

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

What the ADEV estimator needs besides, an encoding's line dual, is stated over
ADEV's dual relation in `RePPL.Inference.ADEV.Dual.Line`.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Requests.Parameters

open RePPL.Inference.Exact.Requests

open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution

/-- How an ambient valid point enters a program with a typed parameter, and how
an ambient direction enters its estimator. The carrier is the program's
parameter type and the tangent is the estimator's direction type. -/
structure ParameterEncoding {ty : Ty} (euclidean : Directional.Euclidean ty)
    (valid : ty.denote base → Prop) (carrier tangent : Ty) where
  carrierType : FirstOrder carrier
  tangentType : FirstOrder tangent
  point : { point // valid point } → carrier.denote base
  point_measurable : MeasurableMap (euclidean.validSpace valid) carrierType.space point
  direction : ty.denote base → tangent.denote base

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : Directional.Euclidean ty}
  {valid : ty.denote base → Prop}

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

@[trust_claim] theorem encode_measurable
    (encoding : ParameterEncoding euclidean valid carrier tangent) :
    MeasurableMap (euclidean.validSpace valid) encoding.context.space encoding.encode :=
  Space.pair_measurable encoding.point_measurable (MeasurableMap.constant _ _ ())

end ParameterEncoding

section Answer

variable {ty carrier tangent : Ty} {euclidean : Directional.Euclidean ty}
  {valid : ty.denote base → Prop}

/-- Delivery as one Church estimator `v, θ ⊢ G : Prob (ℝ × ℝ)` over the typed
parameter. At every valid point and every ambient direction, run at the encoded
direction over the encoded point, it realizes the family's law there. -/
@[implicit_reducible, trust_claim] def churchDirectionalFamilyAt
    (encoding : ParameterEncoding euclidean valid carrier tangent) :
    Core.Request.Interface (Directional.EstimatorFamily valid) where
  Exhibit := [carrier, tangent] ⊢ Prob (ℝ × ℝ)
  realizes program family :=
    ∃ interpretation : FirstOrderInterpretation encoding.estimatorContext Directional.pair_type program,
      ∀ (point : { point // valid point }) (direction : ty.denote base),
        (interpretation).kernel (encoding.direction direction, encoding.point point, ()) =
          family point direction

/-- A directional-derivative answer for a real family over a typed parameter:
the exact jet, qualified by a Church estimator that estimates it. -/
abbrev DirectionalAnswerAt (encoding : ParameterEncoding euclidean valid carrier tangent)
    {grade : Grade} (program : Code [carrier] grade (ty% ℝ)) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify (Directional.directionalRequest euclidean valid (semanticValue _))
        (churchDirectionalFamilyAt encoding) Directional.estimatesJet).pullback
      (Exact.Plan.familyView (euclidean.validSpace valid) encoding.context (.real .all) encoding.encode
        encoding.encode_measurable))
    program

/-- Package the source interpretation, the directional law of its kernel, and an
estimator whose laws, at the encoded point and direction, estimate the jet. -/
@[trust_claim] noncomputable def directionalAnswerAt
    (encoding : ParameterEncoding euclidean valid carrier tangent) {grade : Grade}
    {program : Code [carrier] grade (ty% ℝ)}
    (interpretation : FirstOrderInterpretation encoding.context (.real .all) program)
    {jet : Directional.DirectionalJet valid}
    (law : Directional.DirectionalLaw euclidean valid
      ((interpretation).kernel.precomp encoding.encode encoding.encode_measurable) jet)
    (estimator : [carrier, tangent] ⊢ Prob (ℝ × ℝ))
    (estimatorInterpretation : FirstOrderInterpretation encoding.estimatorContext
      Directional.pair_type estimator)
    (estimates : Directional.estimatesJet jet fun point direction =>
      (estimatorInterpretation).kernel (encoding.direction direction, encoding.point point, ())) :
    DirectionalAnswerAt encoding program where
  exhibit := estimator
  holds := Exact.Plan.law_view_of interpretation
    ⟨_, ⟨jet, law, estimates⟩, estimatorInterpretation, fun _ _ => rfl⟩

namespace DirectionalAnswerAt

variable {encoding : ParameterEncoding euclidean valid carrier tangent} {grade : Grade}
  {program : Code [carrier] grade (ty% ℝ)}

/-- Some exact jet of an answer's target is estimated by its estimator's laws. -/
@[trust_claim] theorem qualified (answer : DirectionalAnswerAt encoding program) :
    ∃ jet : Directional.DirectionalJet valid,
      Directional.DirectionalLaw euclidean valid
          (Exact.Plan.familyView (euclidean.validSpace valid) encoding.context (.real .all)
            encoding.encode encoding.encode_measurable answer.target)
          jet ∧ Directional.estimatesJet jet answer.witness :=
  (Core.Request.pullback_sat _ _ _ _).mp answer.satisfaction

/-- The exact jet an answer's estimator estimates. -/
noncomputable def jet (answer : DirectionalAnswerAt encoding program) :
    Directional.DirectionalJet valid :=
  Classical.choose answer.qualified

/-- The jet is the directional law of the answer's target. -/
@[trust_claim] theorem law (answer : DirectionalAnswerAt encoding program) :
    Directional.DirectionalLaw euclidean valid
      (Exact.Plan.familyView (euclidean.validSpace valid) encoding.context (.real .all) encoding.encode
        encoding.encode_measurable answer.target)
      answer.jet :=
  (Classical.choose_spec answer.qualified).1

/-- The estimator's laws estimate the jet. -/
@[trust_claim] theorem estimates (answer : DirectionalAnswerAt encoding program) :
    Directional.estimatesJet answer.jet answer.witness :=
  (Classical.choose_spec answer.qualified).2

end DirectionalAnswerAt

end Answer

/-! ### The identity encoding -/

section Identity

variable {ty : Ty}

/-- The program takes the ambient type, the point is itself, and the direction
is itself. This is the encoding `DirectionalAnswer` uses. -/
def identityEncoding (euclidean : Directional.Euclidean ty) (valid : ty.denote base → Prop) :
    ParameterEncoding euclidean valid ty ty where
  carrierType := euclidean.firstOrder
  tangentType := euclidean.firstOrder
  point := Subtype.val
  point_measurable := Space.comap_map Subtype.val euclidean.firstOrder.space
  direction := fun direction => direction

/-- Under the identity encoding the typed delivery is the existing one. -/
@[trust_claim] theorem churchDirectionalFamilyAt_identity (euclidean : Directional.Euclidean ty)
    (valid : ty.denote base → Prop) :
    churchDirectionalFamilyAt (identityEncoding euclidean valid) =
      Directional.churchDirectionalFamily euclidean valid :=
  rfl

/-- Under the identity encoding the typed answer is the existing answer. -/
@[trust_claim] theorem directionalAnswerAt_identity (euclidean : Directional.Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :
    DirectionalAnswerAt (identityEncoding euclidean valid) program =
      Directional.DirectionalAnswer euclidean valid program :=
  rfl

/-- Under the identity encoding the typed builder is the existing builder. -/
@[trust_claim] theorem directionalAnswerAt_identity_builder (euclidean : Directional.Euclidean ty)
    (valid : ty.denote base → Prop) {grade : Grade} {program : Code [ty] grade (ty% ℝ)}
    (interpretation : FirstOrderInterpretation euclidean.parameter_context (.real .all) program)
    {jet : Directional.DirectionalJet valid}
    (law : Directional.DirectionalLaw euclidean valid
      ((interpretation).kernel.precomp (Directional.encodeParameter valid)
        (Directional.encodeParameter_measurable euclidean valid))
      jet)
    (estimator : [ty, ty] ⊢ Prob (ℝ × ℝ))
    (estimatorInterpretation : FirstOrderInterpretation euclidean.estimator_context
      Directional.pair_type estimator)
    (estimates : Directional.estimatesJet jet fun point direction =>
      (estimatorInterpretation).kernel (direction, point.val, ())) :
    directionalAnswerAt (identityEncoding euclidean valid) interpretation law estimator
        estimatorInterpretation estimates =
      Directional.directionalAnswer euclidean valid interpretation law estimator
        estimatorInterpretation estimates :=
  rfl

end Identity

/-! ### The positive encoding -/

/-- The line through a positive point, kept positive: the line where it is
positive, and the point elsewhere. A derivative at step zero reads only a
stretch around zero, where the line is positive. -/
noncomputable def positiveCurve (point : { value : selection.Carrier // lt zero value })
    (direction : selection.Carrier) :
    selection.Carrier → { value : selection.Carrier // lt zero value } :=
  fun step =>
    @dite _ (lt zero (line point.val direction step)) (Classical.propDecidable _)
      (fun inside => ⟨_, inside⟩) (fun _ => point)

/-- The kept curve is the line wherever the line is positive. -/
@[trust_claim] theorem positiveCurve_of_positive
    (point : { value : selection.Carrier // lt zero value }) (direction step : selection.Carrier)
    (inside : lt zero (line point.val direction step)) :
    positiveCurve point direction step = ⟨_, inside⟩ :=
  @dite_eq_left _ (Classical.propDecidable _) inside _ _ _

/-- A positive real parameter: the program takes `ℝ>0`, and its estimator takes
the ambient real direction. -/
@[trust_claim] noncomputable def positiveEncoding :
    ParameterEncoding Directional.Euclidean.real (fun point => lt zero point.val) (ty% ℝ>0)
      (ty% ℝ) where
  carrierType := .real .positive
  tangentType := .real .all
  point := fun point => ⟨point.val.val, point.property⟩
  point_measurable := by
    intro region measurable
    obtain ⟨target, targetMeasurable, rfl⟩ :=
      (Space.comap_measurable_iff Subtype.val borel region).mp measurable
    exact Space.comap_map Subtype.val (FirstOrder.real .all).space
      (Space.comap_map Subtype.val borel targetMeasurable)
  direction := fun direction => direction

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
@[trust_claim] theorem projectFirst_pure {context : Ctx} {left right : Ty}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (boundVar : Var context (ty% left × right)) : Pure (Phrase.projectFirst (.var boundVar)) :=
  Bool.and_eq_true_iff.mpr ⟨leftType.total,
    Bool.and_eq_true_iff.mpr ⟨rightType.total, (FirstOrder.product leftType rightType).total⟩⟩

/-- The second projection of such a variable is pure. -/
@[trust_claim] theorem projectSecond_pure {context : Ctx} {left right : Ty}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (boundVar : Var context (ty% left × right)) : Pure (Phrase.projectSecond (.var boundVar)) :=
  Bool.and_eq_true_iff.mpr ⟨leftType.total,
    Bool.and_eq_true_iff.mpr ⟨rightType.total, (FirstOrder.product leftType rightType).total⟩⟩

namespace ParameterEncoding

variable {leftTy rightTy leftCarrier rightCarrier leftTangent rightTangent : Ty}
  {leftEuclidean : Directional.Euclidean leftTy} {rightEuclidean : Directional.Euclidean rightTy}
  {leftValid : leftTy.denote base → Prop} {rightValid : rightTy.denote base → Prop}

/-- Two encodings side by side. A pair is valid when each coordinate is, and
each coordinate of a point or a direction enters through its own encoding. -/
@[trust_claim] def product
    (left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent)
    (right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent) :
    ParameterEncoding (.product leftEuclidean rightEuclidean)
      (fun point => leftValid point.1 ∧ rightValid point.2) (ty% leftCarrier × rightCarrier)
      (ty% leftTangent × rightTangent) where
  carrierType := .product left.carrierType right.carrierType
  tangentType := .product left.tangentType right.tangentType
  point := fun point =>
    (left.point ⟨point.val.1, point.property.1⟩, right.point ⟨point.val.2, point.property.2⟩)
  point_measurable := Space.pair_measurable (MeasurableMap.comp left.point_measurable
      (measurable_into_comap (function := Subtype.val)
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
    Binding.Substitution [leftTangent, leftCarrier]
      [.product leftTangent rightTangent, .product leftCarrier rightCarrier]
  | _, .head => ch% carrier, tangent ⊢ tangent.1
  | _, .tail .head => ch% carrier, tangent ⊢ carrier.1

/-- The right coordinate's, read from the second projections. -/
def secondProjections (leftTangent rightTangent leftCarrier rightCarrier : Ty) :
    Binding.Substitution [rightTangent, rightCarrier]
      [.product leftTangent rightTangent, .product leftCarrier rightCarrier]
  | _, .head => ch% carrier, tangent ⊢ tangent.2
  | _, .tail .head => ch% carrier, tangent ⊢ carrier.2

@[trust_claim] theorem firstProjections_measurable
    (left : ParameterEncoding leftEuclidean leftValid leftCarrier leftTangent)
    (right : ParameterEncoding rightEuclidean rightValid rightCarrier rightTangent) :
    MeasurableSubstitution left.estimatorContext (left.product right).estimatorContext
      (firstProjections leftTangent rightTangent leftCarrier rightCarrier) where
  pure :=
    @fun ty boundVar => match ty, boundVar with
      | _, .head => projectFirst_pure left.tangentType right.tangentType _
      | _, .tail .head => projectFirst_pure left.carrierType right.carrierType _
  measurable :=
    @fun ty boundVar => match ty, boundVar with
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
  pure :=
    @fun ty boundVar => match ty, boundVar with
      | _, .head => projectSecond_pure left.tangentType right.tangentType _
      | _, .tail .head => projectSecond_pure left.carrierType right.carrierType _
  measurable :=
    @fun ty boundVar => match ty, boundVar with
      | _, .head => ValueMeasurable.snd (leftType := left.tangentType)
          (rightType := right.tangentType)
          (ValueMeasurable.var (left.product right).estimatorContext .head)
      | _, .tail .head => ValueMeasurable.snd (leftType := left.carrierType)
          (rightType := right.carrierType)
          (ValueMeasurable.var (left.product right).estimatorContext (.tail .head))

end ParameterEncoding

/-! ### An encoding on a smaller domain -/

namespace ParameterEncoding

variable {ty carrier tangent : Ty} {euclidean : Directional.Euclidean ty}
  {valid : ty.denote base → Prop}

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

end ParameterEncoding

end RePPL.Inference.ADEV.Requests.Parameters
