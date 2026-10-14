import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Guarantee
import Problib.Inference.Derivative.Continuous.Estimate
import Problib.Analysis.Real.Directional
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Directional derivatives of continuous expectation families, delivered as
Church estimators.

A family `θ ⊢ L : Prob ℝ` has an expectation at every valid parameter. The
request asks for its derivative along every line through every valid parameter.
Satisfaction keeps a total extension of the expectation, its certified agreement
with the source at every valid parameter, a stretch of every line that stays
valid, and the derivative along the line. The finite analogue is
`derivativeFamilyRequest` in RePPL/Ag/Differentiation.lean.

A derivative at one point depends on the family near that point. Two families
can agree at a point and differ in slope, so the request quantifies over the
valid domain rather than over one parameter. A domain with an isolated point
cannot be satisfied there, because no line stays inside it.

The answer qualifies the exact request. Its candidate is one Church estimator
`θ, v ⊢ G : Prob (ℝ × ℝ)`, read as the family of its laws, and the guarantee
`estimatesJet` relates the exact jet to that family: the first coordinate
estimates the expectation and the second the derivative in direction `v`. The
second marginal is directionally unbiased in the sense the RePPL appendix
defines, and the certified mean carries the finite absolute first moment.
Linearity in the direction is a separate fact about the estimator and is not
requested here.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open Ch Ch.Semantics

/-- Church types whose carrier is a real coordinate space: the reals and
products of them. A line through a parameter needs this structure. -/
inductive Euclidean : Ty → Type where
  | real : Euclidean (ty% ℝ)
  | product {left right : Ty} : Euclidean left → Euclidean right →
      Euclidean (ty% left × right)

namespace Euclidean

/-- A Euclidean type has a first-order carrier. -/
theorem firstOrder : {ty : Ty} → Euclidean ty → FirstOrder ty
  | _, .real => .real
  | _, .product left right => .product left.firstOrder right.firstOrder

/-- The line through `point` in `direction`, one real coordinate at a time. -/
noncomputable def line : {ty : Ty} → Euclidean ty → ty.denote base → ty.denote base →
    selection.Carrier → ty.denote base
  | _, .real, point, direction => Problib.Analysis.Real.line point direction
  | _, .product left right, point, direction =>
      lineProduct (left.line point.1 direction.1) (right.line point.2 direction.2)

/-- A line passes through its point at step zero. -/
@[trust_claim] theorem line_zero : {ty : Ty} → (euclidean : Euclidean ty) →
    (point direction : ty.denote base) → euclidean.line point direction zero = point
  | _, .real, point, direction => line_at_zero point direction
  | _, .product left right, point, direction => by
      show (left.line point.1 direction.1 zero, right.line point.2 direction.2 zero) = point
      rw [left.line_zero, right.line_zero]
      rfl

/-- Negate a direction coordinate by coordinate. This operation makes no
claim about additivity of a delivered directional estimator. -/
@[trust_claim] noncomputable def negateDirection : {ty : Ty} → Euclidean ty → ty.denote base → ty.denote base
  | _, .real, direction => neg direction
  | _, .product left right, direction =>
      (left.negateDirection direction.1, right.negateDirection direction.2)

/-- The opposite direction reflects the parameter line's step. -/
@[trust_claim] theorem line_negateDirection : {ty : Ty} → (euclidean : Euclidean ty) →
    (point direction : ty.denote base) → (step : selection.Carrier) →
    euclidean.line point (euclidean.negateDirection direction) step =
      euclidean.line point direction (neg step)
  | _, .real, point, direction, step => by
      simp only [line, negateDirection, Problib.Analysis.Real.line, neg_mul, mul_neg]
  | _, .product left right, point, direction, step => by
      exact Prod.ext (left.line_negateDirection point.1 direction.1 step)
        (right.line_negateDirection point.2 direction.2 step)

/-- The environment of a family: one parameter. -/
theorem parameter_context {ty : Ty} (euclidean : Euclidean ty) : FirstOrderContext [ty] :=
  ⟨euclidean.firstOrder, True.intro⟩

/-- The environment of an estimator: the direction at the head, the parameter
below it. -/
theorem estimator_context {ty : Ty} (euclidean : Euclidean ty) :
    FirstOrderContext [ty, ty] :=
  ⟨euclidean.firstOrder, euclidean.parameter_context⟩

/-- The valid parameters, measured as a subspace of the parameter carrier. -/
noncomputable def validSpace {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) : Space { point // valid point } :=
  Space.comap Subtype.val euclidean.firstOrder.space

end Euclidean

/-- A valid parameter enters the family's environment as its only variable. -/
def encodeParameter {ty : Ty} (valid : ty.denote base → Prop) :
    { point // valid point } → Env base [ty] :=
  fun point => (point.val, ())

@[trust_claim] theorem encodeParameter_measurable {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) :
    MeasurableMap (euclidean.validSpace valid) euclidean.parameter_context.space
      (encodeParameter valid) :=
  Space.pair_measurable (Space.comap_map Subtype.val euclidean.firstOrder.space)
    (MeasurableMap.constant _ _ ())

/-- Every line through `point` stays valid for a positive stretch on both sides.
A derivative along the line reads the family only there. -/
def DirectionalNeighborhood {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) (point : ty.denote base) : Prop :=
  ∀ direction : ty.denote base, NearZero fun step => valid (euclidean.line point direction step)

namespace DirectionalNeighborhood

variable {ty : Ty} {euclidean : Euclidean ty}

/-- A function positive at a point stays positive along every line through it
for a while, when it is continuous along each of those lines. -/
@[trust_claim] theorem of_positive (function : ty.denote base → selection.Carrier) {point : ty.denote base}
    (continuous : ∀ direction : ty.denote base,
      Approaches (fun step => function (euclidean.line point direction step)) (function point))
    (positive : lt zero (function point)) :
    DirectionalNeighborhood euclidean (fun parameter => lt zero (function parameter)) point := by
  intro direction
  obtain ⟨radius, radiusPositive, close⟩ := continuous direction (function point) positive
  refine ⟨radius, radiusPositive, fun step small => ?_⟩
  show lt zero (function (euclidean.line point direction step))
  by_cases atZero : step = zero
  · rw [atZero, euclidean.line_zero]
    exact positive
  · have shifted := add_lt_add_right (function point) (abs_lt.mp (close step atZero small)).1
    rwa [add_comm (neg (function point)), add_neg, sub_add_cancel] at shifted

/-- A function positive at a point and differentiable along every line through
it stays positive along each line for a while. -/
@[trust_claim] theorem of_differentiable (function : ty.denote base → selection.Carrier)
    {point : ty.denote base}
    (differentiable : ∀ direction : ty.denote base, ∃ slope : selection.Carrier,
      HasDirectionalDerivative function (euclidean.line point direction) slope)
    (positive : lt zero (function point)) :
    DirectionalNeighborhood euclidean (fun parameter => lt zero (function parameter)) point := by
  refine of_positive function (fun direction => ?_) positive
  obtain ⟨_, derivative⟩ := differentiable direction
  have continuous := hasDerivative_continuous derivative
  rw [euclidean.line_zero] at continuous
  refine approaches_congr_near one_positive (fun displacement _ _ => ?_) continuous
  show function (euclidean.line point direction (add zero displacement)) = _
  rw [add_comm zero displacement, add_zero]

/-- Every line through a positive real stays positive for a while. -/
@[trust_claim] theorem positive {point : selection.Carrier} (positive : lt zero point) :
    DirectionalNeighborhood Euclidean.real (fun parameter => lt zero parameter) point :=
  of_differentiable (euclidean := .real) (fun parameter => parameter) (fun direction =>
    ⟨_, hasDerivative_add (hasDerivative_const point zero)
      (hasDerivative_smul direction (hasDerivative_identity zero))⟩) positive

/-- A neighborhood of the first coordinate is one of the pair. -/
@[trust_claim] theorem left {left right : Ty} {leftEuclidean : Euclidean left}
    {rightEuclidean : Euclidean right} {valid : left.denote base → Prop}
    {point : left.denote base × right.denote base}
    (neighborhood : DirectionalNeighborhood leftEuclidean valid point.1) :
    DirectionalNeighborhood (.product leftEuclidean rightEuclidean)
      (fun parameter => valid parameter.1) point :=
  fun direction => neighborhood direction.1

/-- A neighborhood of the second coordinate is one of the pair. -/
@[trust_claim] theorem right {left right : Ty} {leftEuclidean : Euclidean left}
    {rightEuclidean : Euclidean right} {valid : right.denote base → Prop}
    {point : left.denote base × right.denote base}
    (neighborhood : DirectionalNeighborhood rightEuclidean valid point.2) :
    DirectionalNeighborhood (.product leftEuclidean rightEuclidean)
      (fun parameter => valid parameter.2) point :=
  fun direction => neighborhood direction.2

/-- Two neighborhoods of a point meet in one: take the smaller stretch. -/
@[trust_claim] theorem and {first second : ty.denote base → Prop} {point : ty.denote base}
    (left : DirectionalNeighborhood euclidean first point)
    (right : DirectionalNeighborhood euclidean second point) :
    DirectionalNeighborhood euclidean (fun parameter => first parameter ∧ second parameter)
      point :=
  fun direction => (left direction).and (right direction)

end DirectionalNeighborhood

/-- A primal value and a directional derivative at every valid parameter. -/
structure DirectionalJet {ty : Ty} (valid : ty.denote base → Prop) : Type where
  value : { point // valid point } → selection.Carrier
  derivative : { point // valid point } → ty.denote base → selection.Carrier

/-- The exact directional derivatives of the expectation of a real family. The
expectation is extended to a total function, certified against the source at
every valid parameter, and differentiated along every line through each one. -/
def DirectionalLaw {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (kernel : Kernel (euclidean.validSpace valid) borel) (jet : DirectionalJet valid) :
    Prop :=
  ∃ expectation : ty.denote base → selection.Carrier,
    (∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample) (expectation point.val)) ∧
    ∀ point : { point // valid point },
      jet.value point = expectation point.val ∧
        DirectionalNeighborhood euclidean valid point.val ∧
          ∀ direction : ty.denote base,
            HasDirectionalDerivative expectation (euclidean.line point.val direction)
              (jet.derivative point direction)

/-- Directional derivatives of an expectation family, delivered through a
caller-chosen interface. -/
@[implicit_reducible, trust_claim] def directionalRequest {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (delivery : Interface (DirectionalJet valid)) :
    Request (Kernel (euclidean.validSpace valid) borel) :=
  request delivery fun kernel jet => DirectionalLaw euclidean valid kernel jet

/-- The pair carrier of an estimator's output. -/
theorem pair_type : FirstOrder (ty% ℝ × ℝ) := .product .real .real

/-- The laws of an estimator over value and slope pairs, at every valid
parameter and every direction. -/
abbrev EstimatorFamily {ty : Ty} (valid : ty.denote base → Prop) : Type :=
  { point // valid point } → ty.denote base → Measure pair_type.space

/-- An estimator family estimates a jet: at every valid parameter and every
direction, its first coordinate's mean is the value and its second's the
directional derivative. -/
def estimatesJet {ty : Ty} {valid : ty.denote base → Prop} :
    Guarantee (DirectionalJet valid) (EstimatorFamily valid) :=
  fun jet family => ∀ (point : { point // valid point }) (direction : ty.denote base),
    Problib.Inference.Derivative.Continuous.Estimates (family point direction)
      (fun pair => pair.1) (fun pair => pair.2) (jet.value point) (jet.derivative point direction)

/-- Delivery as one Church estimator `θ, v ⊢ G : Prob (ℝ × ℝ)`, which realizes
the family of its laws at every valid parameter and every direction. -/
@[implicit_reducible, trust_claim] def churchDirectionalFamily {ty : Ty} (euclidean : Euclidean ty)
    (valid : ty.denote base → Prop) : Interface (EstimatorFamily valid) where
  Exhibit := [ty, ty] ⊢ Prob (ℝ × ℝ)
  realizes program family :=
    ∃ interpretation : Interpretation euclidean.estimator_context pair_type program,
      ∀ (point : { point // valid point }) (direction : ty.denote base),
        ⟦interpretation⟧ (direction, point.val, ()) = family point direction

/-- A directional-derivative answer for a real family: the exact jet,
qualified by a Church estimator that estimates it. -/
abbrev DirectionalAnswer {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    {grade : Grade} (program : Code [ty] grade (ty% ℝ)) :=
  Answer (churchLawSubject [ty] grade (ty% ℝ))
    ((qualify (directionalRequest euclidean valid (semanticValue _))
        (churchDirectionalFamily euclidean valid) estimatesJet).pullback
      (familyView (euclidean.validSpace valid) euclidean.parameter_context .real
        (encodeParameter valid) (encodeParameter_measurable euclidean valid))) program

/-- Package the source interpretation, the directional law of its kernel, and an
estimator whose laws estimate the jet. -/
@[trust_claim] noncomputable def directionalAnswer {ty : Ty} (euclidean : Euclidean ty)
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
    DirectionalAnswer euclidean valid program where
  exhibit := estimator
  ledger := .nil
  holds := law_holds_of interpretation
    ⟨_, ⟨jet, law, estimates⟩, estimatorInterpretation, fun _ _ => rfl⟩

namespace DirectionalLaw

variable {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
  {kernel : Kernel (euclidean.validSpace valid) borel} {jet : DirectionalJet valid}

/-- The delivered value is every certified expectation of the kernel. -/
@[trust_claim] theorem value_eq (law : DirectionalLaw euclidean valid kernel jet)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample) (expectation point.val))
    (point : { point // valid point }) : jet.value point = expectation point.val := by
  rcases law with ⟨chosen, chosenLaw, pointwise⟩
  exact (pointwise point).1.trans ((chosenLaw point).unique (agreement point))

/-- The delivered derivative is the derivative, along each line, of every total
function that agrees with the kernel's certified expectations. Agreement at the
point alone would not do: the line leaves the point at once, and the directional
neighborhood keeps it where the two functions still agree. -/
@[trust_claim] theorem hasDirectionalDerivative (law : DirectionalLaw euclidean valid kernel jet)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample) (expectation point.val))
    (point : { point // valid point }) (direction : ty.denote base) :
    HasDirectionalDerivative expectation (euclidean.line point.val direction)
      (jet.derivative point direction) := by
  rcases law with ⟨chosen, chosenLaw, pointwise⟩
  apply HasDerivative.congr_near_zero _ ((pointwise point).2.2 direction)
  refine ((pointwise point).2.1 direction).mono fun step inside => ?_
  let next : { point // valid point } := ⟨euclidean.line point.val direction step, inside⟩
  exact (chosenLaw next).unique (agreement next)

end DirectionalLaw

namespace DirectionalAnswer

variable {ty : Ty} {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
  {grade : Grade} {program : Code [ty] grade (ty% ℝ)}

/-- Some exact jet of an answer's target is estimated by its estimator's laws. -/
@[trust_claim] theorem qualified (answer : DirectionalAnswer euclidean valid program) :
    ∃ jet : DirectionalJet valid,
      DirectionalLaw euclidean valid
        (familyView (euclidean.validSpace valid) euclidean.parameter_context .real
          (encodeParameter valid) (encodeParameter_measurable euclidean valid) answer.target) jet ∧
        estimatesJet jet answer.witness :=
  (Request.pullback_sat _ _ _ _).mp answer.satisfaction

/-- The exact jet an answer's estimator estimates. -/
noncomputable def jet (answer : DirectionalAnswer euclidean valid program) : DirectionalJet valid :=
  Classical.choose answer.qualified

/-- The jet is the directional law of the answer's target. -/
@[trust_claim] theorem law (answer : DirectionalAnswer euclidean valid program) :
    DirectionalLaw euclidean valid
      (familyView (euclidean.validSpace valid) euclidean.parameter_context .real
        (encodeParameter valid) (encodeParameter_measurable euclidean valid) answer.target)
      answer.jet :=
  (Classical.choose_spec answer.qualified).1

/-- The estimator's laws estimate the jet. -/
@[trust_claim] theorem estimates (answer : DirectionalAnswer euclidean valid program) :
    estimatesJet answer.jet answer.witness :=
  (Classical.choose_spec answer.qualified).2

/-- An answer's target is the source kernel read at the encoded parameter. -/
@[trust_claim] theorem target_apply (answer : DirectionalAnswer euclidean valid program)
    (interpretation : Interpretation euclidean.parameter_context .real program)
    (point : { point // valid point }) :
    familyView (euclidean.validSpace valid) euclidean.parameter_context .real
      (encodeParameter valid) (encodeParameter_measurable euclidean valid)
      answer.target point = ⟦interpretation⟧ (point.val, ()) :=
  law_target_apply answer interpretation point

/-- The delivered derivative is the derivative, along each line, of every
extension of the source expectations. -/
@[trust_claim] theorem correct (answer : DirectionalAnswer euclidean valid program)
    (interpretation : Interpretation euclidean.parameter_context .real program)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (⟦interpretation⟧ (point.val, ())) (fun sample => sample)
        (expectation point.val))
    (point : { point // valid point }) (direction : ty.denote base) :
    HasDirectionalDerivative expectation (euclidean.line point.val direction)
      (answer.jet.derivative point direction) :=
  answer.law.hasDirectionalDerivative expectation
    (fun next => (answer.target_apply interpretation next) ▸ agreement next) point direction

/-- The delivered value is the certified source expectation. -/
@[trust_claim] theorem value_correct (answer : DirectionalAnswer euclidean valid program)
    (interpretation : Interpretation euclidean.parameter_context .real program)
    (expectation : ty.denote base → selection.Carrier)
    (agreement : ∀ point : { point // valid point },
      HasRealIntegral (⟦interpretation⟧ (point.val, ())) (fun sample => sample)
        (expectation point.val))
    (point : { point // valid point }) :
    answer.jet.value point = expectation point.val :=
  answer.law.value_eq expectation
    (fun next => (answer.target_apply interpretation next) ▸ agreement next) point

/-- Two answers for the same source deliver the same jet, whatever their
estimators. -/
@[trust_claim] theorem unique (left right : DirectionalAnswer euclidean valid program)
    (point : { point // valid point }) (direction : ty.denote base) :
    left.jet.value point = right.jet.value point ∧
      left.jet.derivative point direction = right.jet.derivative point direction := by
  rcases right.law with ⟨chosen, chosenLaw, pointwise⟩
  have agreement : ∀ next : { point // valid point },
      HasRealIntegral (familyView (euclidean.validSpace valid) euclidean.parameter_context .real
        (encodeParameter valid) (encodeParameter_measurable euclidean valid) left.target next) (fun sample => sample) (chosen next.val) := by
    intro next
    rw [Answer.target_eq left right]
    exact chosenLaw next
  refine ⟨(left.law.value_eq chosen agreement point).trans
    (pointwise point).1.symm, ?_⟩
  exact HasDerivative.unique
    (left.law.hasDirectionalDerivative chosen agreement point direction)
    ((pointwise point).2.2 direction)

/-- The delivered estimator's second marginal is directionally unbiased for the
delivered derivative, as the RePPL appendix defines the relation, under every
interpretation of the estimator. -/
@[trust_claim] theorem directionallyUnbiased (answer : DirectionalAnswer euclidean valid program)
    (estimator : Interpretation euclidean.estimator_context pair_type answer.exhibit)
    (point : { point // valid point }) :
    Problib.Inference.Derivative.Continuous.DirectionallyUnbiased (answer.jet.derivative point)
      (fun direction => (⟦estimator⟧ (direction, point.val, ())).map Prod.snd
        (Space.second_measurable borel borel)) := by
  obtain ⟨chosen, laws⟩ := answer.realization
  have same : ⟦chosen⟧ = ⟦estimator⟧ := Interpretation.unique chosen estimator
  rw [← same]
  exact (Problib.Inference.Derivative.Continuous.directionallyUnbiased_second_iff _ _).mpr fun direction =>
    by rw [laws point direction]; exact (answer.estimates point direction).tangentMean

/-- The delivered estimator's first coordinate estimates the source expectation,
under every interpretation of the estimator. -/
@[trust_claim] theorem primal (answer : DirectionalAnswer euclidean valid program)
    (estimator : Interpretation euclidean.estimator_context pair_type answer.exhibit)
    (point : { point // valid point }) (direction : ty.denote base) :
    HasRealIntegral (⟦estimator⟧ (direction, point.val, ())) (fun pair => pair.1)
      (answer.jet.value point) := by
  obtain ⟨chosen, laws⟩ := answer.realization
  have same : ⟦chosen⟧ = ⟦estimator⟧ := Interpretation.unique chosen estimator
  rw [← same, laws point direction]
  exact (answer.estimates point direction).primalMean

end DirectionalAnswer

end RePPL.Ag.Continuous
