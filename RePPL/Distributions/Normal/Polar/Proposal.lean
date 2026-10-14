import RePPL.Ch.Surface
import RePPL.Ch.Semantics.Conditioning
import RePPL.Ch.Semantics.Retry
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

abbrev pointType : Ty := ty% ℝ × ℝ

theorem pointOrder : FirstOrder pointType := .product .real .real

/-- The Normal family's parameter: a real mean and a positive variance. -/
abbrev parameterType : Ty := ty% ℝ × ℝ>0

theorem parameterOrder : FirstOrder parameterType := .product .real .positive

theorem emptyEnvironment : FirstOrderContext [] := True.intro

theorem realEnvironment : FirstOrderContext [.real] := ⟨.real, True.intro⟩

theorem twoRealEnvironment : FirstOrderContext [.real, .real] := ⟨.real, .real, True.intro⟩

theorem pointEnvironment : FirstOrderContext [pointType] := ⟨pointOrder, True.intro⟩

/-- Two independent real-valued Uniform draws, with the first draw first. -/
ch def unitPair : Prob (ℝ × ℝ) := do
  let first ← Code.uniformReal
  let second ← Code.uniformReal
  return (first, second)

@[trust_claim] noncomputable def unitPairMeaning : Interpretation emptyEnvironment pointOrder unitPair :=
  (Interpretation.uniformReal emptyEnvironment).bind
    ((Interpretation.uniformReal realEnvironment).bind
      (Interpretation.ret _ (ValueMeasurable.pair
        (ValueMeasurable.var twoRealEnvironment (.tail .head))
        (ValueMeasurable.var twoRealEnvironment .head))))

/-- The reference unit-square law uses independent factors. -/
noncomputable def unitSquare : Measure (Space.product borel borel) :=
  Measure.prod restrictedUnit restrictedUnit (Measure.SFinite.ofFinite restrictedUnit_isProbability.to_finite)

/-- The actual two-draw source has the independent product law, not a diagonal coupling. -/
@[trust_claim] theorem unitPair_law : unitPairMeaning.meaning.kernel () = unitSquare := by
  change (Meaning.bind (Interpretation.uniformReal emptyEnvironment).meaning
    ((Interpretation.uniformReal realEnvironment).bind
      (Interpretation.ret _ (ValueMeasurable.pair
        (ValueMeasurable.var twoRealEnvironment (.tail .head))
        (ValueMeasurable.var twoRealEnvironment .head)))).meaning).kernel () = _
  rw [Meaning.bind_apply, Interpretation.uniformReal_law]
  change restrictedUnit.bind _ = restrictedUnit.bind _
  apply congrArg (Measure.bind restrictedUnit)
  apply Kernel.ext
  intro first
  change ((Interpretation.uniformReal realEnvironment).bind
    (Interpretation.ret _ (ValueMeasurable.pair
      (ValueMeasurable.var twoRealEnvironment (.tail .head))
      (ValueMeasurable.var twoRealEnvironment .head)))).meaning.kernel (first, ()) = _
  rw [Interpretation.bind_ret_apply, Interpretation.uniformReal_law]
  rfl

/-- Affine coordinates in the proposal square [-1,1]². -/
ch def squarePoint (point : pointType) ⊢ pointType :=
  (2 * point.1 - 1, 2 * point.2 - 1)

@[trust_claim] theorem squarePoint_measurable : ValueMeasurable pointEnvironment pointOrder squarePoint rfl :=
  ValueMeasurable.pair
    (ValueMeasurable.realSub
      (ValueMeasurable.realMul (ValueMeasurable.real pointEnvironment 2)
        (ValueMeasurable.fst (leftType := .real) (rightType := .real) (ValueMeasurable.var pointEnvironment .head)))
      (ValueMeasurable.real pointEnvironment 1))
    (ValueMeasurable.realSub
      (ValueMeasurable.realMul (ValueMeasurable.real pointEnvironment 2)
        (ValueMeasurable.snd (leftType := .real) (rightType := .real) (ValueMeasurable.var pointEnvironment .head)))
      (ValueMeasurable.real pointEnvironment 1))

def proposal : ⊢ Prob pointType := .bind unitPair (.ret squarePoint)

@[trust_claim] noncomputable def proposalMeaning : Interpretation emptyEnvironment pointOrder proposal :=
  unitPairMeaning.bind (Interpretation.ret squarePoint squarePoint_measurable)

-- Stays `def … := ch%`: `ch def`'s mdata changes the cbv proofs of
-- `zero_budget` in Tests.Polar and Tests.NormalFamily.
/-- Squared radius is a pure value, so testing it draws no randomness. -/
def squaredRadius : [pointType] ⊢ ℝ :=
  ch% point ⊢ point.1 * point.1 + point.2 * point.2

@[trust_claim] theorem squaredRadius_measurable : ValueMeasurable pointEnvironment .real squaredRadius rfl :=
  ValueMeasurable.realAdd
    (ValueMeasurable.realMul
      (ValueMeasurable.fst (leftType := .real) (rightType := .real) (ValueMeasurable.var pointEnvironment .head))
      (ValueMeasurable.fst (leftType := .real) (rightType := .real) (ValueMeasurable.var pointEnvironment .head)))
    (ValueMeasurable.realMul
      (ValueMeasurable.snd (leftType := .real) (rightType := .real) (ValueMeasurable.var pointEnvironment .head))
      (ValueMeasurable.snd (leftType := .real) (rightType := .real) (ValueMeasurable.var pointEnvironment .head)))

/-- Reject the origin and the exterior, including the unit circle itself. -/
ch def gate (point : pointType) ⊢ Option pointType :=
  if 0 < squaredRadius then
    (if squaredRadius < 1 then inr point else inl ()) else inl ()

@[trust_claim] theorem gate_measurable : ValueMeasurable pointEnvironment (.sum .unit pointOrder) gate rfl :=
  ValueMeasurable.ite
    (ValueMeasurable.realLt (ValueMeasurable.real pointEnvironment 0) squaredRadius_measurable)
    (ValueMeasurable.ite
      (ValueMeasurable.realLt squaredRadius_measurable (ValueMeasurable.real pointEnvironment 1))
      (ValueMeasurable.inr .unit (ValueMeasurable.var pointEnvironment .head))
      (ValueMeasurable.inl pointOrder (ValueMeasurable.unit pointEnvironment)))
    (ValueMeasurable.inl pointOrder (ValueMeasurable.unit pointEnvironment))

/-- One polar proposal returns either explicit rejection or a point in the open punctured disk. -/
ch def attempt : Prob (Option pointType) := do
  let point ← proposal
  return gate

@[trust_claim] noncomputable def attemptMeaning : Interpretation emptyEnvironment (.sum .unit pointOrder) attempt :=
  proposalMeaning.bind (Interpretation.ret gate gate_measurable)

/-- The bounded source retries proposals, retaining explicit exhaustion. -/
def acceptedPoint (count : Nat) : ⊢ Prob (Option pointType) := ch% retry count attempt

@[trust_claim] noncomputable def acceptedPointMeaning (count : Nat) :
    Interpretation emptyEnvironment (.sum .unit pointOrder) (acceptedPoint count) :=
  Interpretation.retry pointOrder attemptMeaning count

noncomputable def radius (point : Carrier × Carrier) : Carrier :=
  add (mul point.1 point.1) (mul point.2 point.2)

/-- The analytic acceptance domain, excluding both singular and boundary points. -/
def disk : Set (Carrier × Carrier) := fun point => lt zero (radius point) ∧ lt (radius point) one

@[trust_claim] theorem radius_measurable : MeasurableMap (Space.product borel borel) borel radius :=
  measurable_add
    (measurable_mul (Space.first_measurable borel borel) (Space.first_measurable borel borel))
    (measurable_mul (Space.second_measurable borel borel) (Space.second_measurable borel borel))

@[trust_claim] theorem disk_measurable : (Space.product borel borel).Measurable disk :=
  (Space.product borel borel).inter (radius_measurable (measurable_ioi zero))
    (radius_measurable (measurable_iio one))

noncomputable def select (point : Carrier × Carrier) : Unit ⊕ (Carrier × Carrier) := by
  classical
  exact if disk point then Sum.inr point else Sum.inl ()

/-- The source guard denotes exactly the punctured open disk test. -/
@[trust_claim] theorem gate_eval (point : Carrier × Carrier) :
    gate.eval base rfl (point, ()) = select point := by
  classical
  by_cases positive : lt zero (radius point) <;>
    by_cases bounded : lt (radius point) one <;>
      simp [gate, squaredRadius, Phrase.eval, BinaryOp.eval, Var.get, base, boolIndicator,
        ofRat_zero, ofRat_one, select, disk, radius] at positive bounded ⊢ <;> simp_all <;> rfl

/-- Affine map from the unit square to the proposal square. -/
noncomputable def squareMap (point : Carrier × Carrier) : Carrier × Carrier :=
  (sub (mul (selection.ofRat 2) point.1) one, sub (mul (selection.ofRat 2) point.2) one)

@[trust_claim] theorem squareMap_measurable : MeasurableMap (Space.product borel borel)
    (Space.product borel borel) squareMap :=
  Space.pair_measurable
    (measurable_sub (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2))
      (Space.first_measurable borel borel)) (MeasurableMap.constant _ _ one))
    (measurable_sub (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2))
      (Space.second_measurable borel borel)) (MeasurableMap.constant _ _ one))

/-- The proposal kernel is an explicit pushforward of the independent unit-square law. -/
@[trust_claim] theorem proposal_law : proposalMeaning.meaning.kernel () =
    (unitPairMeaning.meaning.kernel ()).map squareMap squareMap_measurable := by
  apply (Interpretation.bind_ret_apply unitPairMeaning squarePoint squarePoint_measurable ()).trans
  congr 1

/-- The concrete source proposal is the affine pushforward of two independent real Uniform laws. -/
@[trust_claim] theorem proposal_product : proposalMeaning.meaning.kernel () =
    unitSquare.map squareMap squareMap_measurable :=
  proposal_law.trans (congrArg (fun measure : Measure (Space.product borel borel) =>
    measure.map squareMap squareMap_measurable) unitPair_law)

@[trust_claim] theorem select_measurable : MeasurableMap (Space.product borel borel)
    (Space.sum (Space.discrete Unit) (Space.product borel borel)) select := by
  have measured : MeasurableMap (Space.product borel borel)
      (Space.sum (Space.discrete Unit) (Space.product borel borel))
      (fun point => gate.eval base rfl (point, ())) := gate_measurable.comp
    (Space.pair_measurable (MeasurableMap.identity (Space.product borel borel))
      (MeasurableMap.constant (Space.product borel borel) (Space.discrete Unit) ()))
  have same : (fun point : Carrier × Carrier => gate.eval base rfl (point, ())) = select :=
    funext gate_eval
  exact same ▸ @measured

/-- The one-attempt source tags its actual square proposal with the exact disk predicate. -/
@[trust_claim] theorem attempt_law : attemptMeaning.meaning.kernel () =
    (proposalMeaning.meaning.kernel ()).map select select_measurable := by
  apply (Interpretation.bind_ret_apply proposalMeaning gate gate_measurable ()).trans
  congr 1
  funext point
  exact gate_eval point

private theorem selected_measure (measure : Measure (Space.product borel borel)) :
    (measure.map select select_measurable).comap
      (MeasurableEmbedding.inr (Space.discrete Unit) (Space.product borel borel)) =
      measure.restrict disk := by
  apply Measure.ext
  intro region measurable
  rw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit)
      (Space.product borel borel)).image_measurable region measurable),
    Measure.restrict_apply _ _ measurable]
  apply congrArg measure
  apply Set.ext
  intro point
  classical
  by_cases inside : disk point
  · simp [Set.preimage, Set.image, Set.inter, select, inside]
  · simp [Set.preimage, Set.image, Set.inter, select, inside]

/-- Successful attempts have exactly the square proposal restricted to the punctured disk. -/
@[trust_claim] theorem attempt_accepted : Interpretation.retryAccepted pointOrder attemptMeaning () =
    (proposalMeaning.meaning.kernel ()).restrict disk :=
  (congrArg (fun measure : Measure (Space.sum (Space.discrete Unit) (Space.product borel borel)) =>
    measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) (Space.product borel borel)))
    attempt_law).trans (selected_measure _)

/-- The acceptance mass is the measure of the disk under the actual proposal. -/
@[trust_claim] theorem acceptance_mass : Interpretation.retryAccepted pointOrder attemptMeaning () Set.univ =
    proposalMeaning.meaning.kernel () disk := by
  exact (congrArg (fun measure : Measure (Space.product borel borel) => measure Set.univ)
    attempt_accepted).trans (Measure.restrict_apply_univ _ _)

/-- Bounded rejection is a probability program at every budget, including zero. -/
@[trust_claim] theorem acceptedPoint_probability (count : Nat) :
    Measure.IsProbability ((acceptedPointMeaning count).meaning.kernel ()) :=
  (acceptedPointMeaning count).probability ()

/-- Exhaustion remains observable and has the geometric mass of rejected disk proposals. -/
@[trust_claim] theorem acceptedPoint_exhausted (count : Nat) :
    (acceptedPointMeaning count).meaning.kernel () (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (Interpretation.retryWeight pointOrder attemptMeaning ()) count :=
  Interpretation.retry_exhausted pointOrder attemptMeaning count ()

end RePPL.Distributions.Normal.Polar
