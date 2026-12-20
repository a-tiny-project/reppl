module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import Probability.Measure.Additive.Comap.Sum
public import Probability.Measure.Kernel.Comap
public import Probability.Measure.Kernel.Product.Transport
public import RePPL.Ch.Meaning.Retry.WithinKernel
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Measurable.Condition
public import RePPL.Ch.Meaning.Safe.Build
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar.Proposal

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

abbrev pointType : Ty := ty% ℝ × ℝ

theorem pointOrder : FirstOrder pointType := .product (.real .all) (.real .all)

/-- The Normal family's parameter: a real mean and a positive variance. -/
abbrev parameterType : Ty := ty% ℝ × ℝ>0

theorem parameterOrder : FirstOrder parameterType := .product (.real .all) (.real .positive)

theorem emptyEnvironment : FirstOrderContext [] := True.intro

theorem realEnvironment : FirstOrderContext [.real .all] := ⟨.real .all, True.intro⟩

theorem twoRealEnvironment : FirstOrderContext [.real .all, .real .all] :=
  ⟨.real .all, .real .all, True.intro⟩

theorem pointEnvironment : FirstOrderContext [pointType] := ⟨pointOrder, True.intro⟩

/-- A Uniform draw carried to the real line, written in the source language. -/
@[reducible] ch def uniformRealSource over context ⊢ Prob ℝ := do
  let draw ← uniform
  return toReal draw

/-- Two independent real-valued Uniform draws, with the first draw first. -/
ch def unitPair : Prob (ℝ × ℝ) := do
  let first ← uniformRealSource
  let second ← uniformRealSource
  return (first, second)

/-- The reference unit-square law uses independent factors. -/
noncomputable def unitSquare : Measure (Space.product borel borel) :=
  Measure.prod restrictedUnit restrictedUnit
    (Measure.SFinite.ofFinite restrictedUnit_isProbability.to_finite)

/-- Affine coordinates in the proposal square [-1,1]². -/
ch def squarePoint (point : pointType) ⊢ pointType :=
  (2 * point.1 - 1, 2 * point.2 - 1)

@[trust_claim] theorem squarePoint_measurable :
    ValueMeasurable pointEnvironment pointOrder squarePoint rfl :=
  ValueMeasurable.pair (leftType := .real .all) (rightType := .real .all)
    (ValueMeasurable.binary (resultType := .real .all) .sub
      (ValueMeasurable.binary (.mul rfl)
        (ValueMeasurable.literal pointEnvironment (.real .all) ⟨2, rfl⟩)
        (ValueMeasurable.fst (leftType := .real .all) (rightType := .real .all)
          (ValueMeasurable.var pointEnvironment .head)))
      (ValueMeasurable.literal pointEnvironment (.real .all) ⟨1, rfl⟩))
    (ValueMeasurable.binary (resultType := .real .all) .sub
      (ValueMeasurable.binary (.mul rfl)
        (ValueMeasurable.literal pointEnvironment (.real .all) ⟨2, rfl⟩)
        (ValueMeasurable.snd (leftType := .real .all) (rightType := .real .all)
          (ValueMeasurable.var pointEnvironment .head)))
      (ValueMeasurable.literal pointEnvironment (.real .all) ⟨1, rfl⟩))

ch def proposal : Prob pointType := do
  let point ← unitPair
  return squarePoint

/-- Squared radius is a pure value, so testing it draws no randomness. -/
ch def squaredRadius (point : pointType) ⊢ ℝ :=
  point.1 * point.1 + point.2 * point.2

@[trust_claim] theorem squaredRadius_measurable :
    ValueMeasurable pointEnvironment (.real .all) squaredRadius rfl :=
  ValueMeasurable.binary (.add rfl)
    (ValueMeasurable.binary (.mul rfl)
      (ValueMeasurable.fst (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var pointEnvironment .head))
      (ValueMeasurable.fst (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var pointEnvironment .head)))
    (ValueMeasurable.binary (.mul rfl)
      (ValueMeasurable.snd (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var pointEnvironment .head))
      (ValueMeasurable.snd (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var pointEnvironment .head)))

/-- Reject the origin and the exterior, including the unit circle itself. -/
ch def gate (point : pointType) ⊢ Option pointType :=
  if 0 < squaredRadius then
    (if squaredRadius < 1 then inr point else inl ()) else inl ()

@[trust_claim] theorem gate_measurable :
    ValueMeasurable pointEnvironment (.sum .unit pointOrder) gate rfl :=
  ValueMeasurable.ite
    (ValueMeasurable.binary (.lt .all)
      (ValueMeasurable.literal pointEnvironment (.real .all) ⟨0, rfl⟩) squaredRadius_measurable)
    (ValueMeasurable.ite
      (ValueMeasurable.binary (.lt .all) squaredRadius_measurable
        (ValueMeasurable.literal pointEnvironment (.real .all) ⟨1, rfl⟩))
      (ValueMeasurable.inr .unit (ValueMeasurable.var pointEnvironment .head))
      (ValueMeasurable.inl pointOrder (ValueMeasurable.unit pointEnvironment)))
    (ValueMeasurable.inl pointOrder (ValueMeasurable.unit pointEnvironment))

/-- One polar proposal returns either explicit rejection or a point in the open punctured disk. -/
ch def proposalAttempt : Prob (Option pointType) := do
  let point ← proposal
  return gate

section Bounded

variable (count : Nat)

/-- The bounded source retries proposals, retaining explicit exhaustion. -/
ch def acceptedPoint : Prob (Option pointType) :=
  promote (retryWithin count proposalAttempt)

end Bounded

def pointLift (point : Carrier × Carrier) : pointType.denote base :=
  (Carrier.Stock.Real.realLift point.1, Carrier.Stock.Real.realLift point.2)

theorem pointLift_measurable :
    MeasurableMap (Space.product borel borel) pointOrder.space pointLift :=
  Space.product_map Carrier.Stock.Real.realLift_measurable Carrier.Stock.Real.realLift_measurable

def attemptLift : Unit ⊕ (Carrier × Carrier) → (Ty.sum .unit pointType).denote base :=
  Sum.map id pointLift

theorem attemptLift_measurable :
    MeasurableMap (Space.sum (Space.discrete Unit) (Space.product borel borel))
      (.sum .unit pointOrder : FirstOrder (.sum .unit pointType)).space attemptLift :=
  MeasurableMap.sum_map (MeasurableMap.identity _) pointLift_measurable

@[trust_claim] theorem uniformRealSource_reading {context : Ctx}
    {environment : FirstOrderContext context} :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (uniformRealSource (context := context)) :=
  Meaning.Safe.FirstOrder.FirstOrderInterpretation.uniformReal

@[trust_claim] theorem uniformReal_lift {context : Ctx} {environment : FirstOrderContext context}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (uniformRealSource (context := context)))
    (input : Env base context) :
    reading.kernel input =
      restrictedUnit.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable :=
  (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_uniformReal_apply reading input).trans
    (by
      rw [← Carrier.Stock.Real.realEquivalence_embedding]
      exact Measure.comap_equivalence restrictedUnit Carrier.Stock.Real.realEquivalence)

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
    gate.eval base rfl (pointLift point, ()) = attemptLift (select point) := by
  classical
  by_cases positive : lt zero (radius point) <;>
    by_cases bounded : lt (radius point) one <;>
      simp [gate, squaredRadius, phrase_eval, BinaryOp.eval, LiteralForm.denote, Var.get, base,
        boolIndicator, ofRat_zero, ofRat_one, select, disk, radius, pointLift, Carrier.Stock.Real.realLift,
        attemptLift] at positive bounded ⊢ <;> simp_all <;> rfl

/-- Affine map from the unit square to the proposal square. -/
noncomputable def squareMap (point : Carrier × Carrier) : Carrier × Carrier :=
  (sub (mul (selection.ofRat 2) point.1) one, sub (mul (selection.ofRat 2) point.2) one)

@[trust_claim] theorem squareMap_measurable :
    MeasurableMap (Space.product borel borel) (Space.product borel borel) squareMap :=
  Space.pair_measurable
    (measurable_sub
      (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2))
        (Space.first_measurable borel borel))
      (MeasurableMap.constant _ _ one))
    (measurable_sub
      (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 2))
        (Space.second_measurable borel borel))
      (MeasurableMap.constant _ _ one))

/-- The proposal law: the unit square pushed onto the proposal square. -/
@[trust_claim] noncomputable def proposalLaw : Measure (Space.product borel borel) :=
  unitSquare.map squareMap squareMap_measurable

/-- The proposal law is a probability law: the unit square has mass one, and a
measurable map keeps it. -/
@[trust_claim] theorem proposalLaw_probability : Measure.IsProbability proposalLaw := by
  apply Measure.IsProbability.map
  constructor
  have productUniv : (Set.univ : Set (Carrier × Carrier)) = Set.product Set.univ Set.univ := by
    funext input
    exact propext ⟨fun _ => ⟨True.intro, True.intro⟩, fun _ => True.intro⟩
  rw [unitSquare, productUniv, Measure.prod_apply_product _ _ _ borel.univ borel.univ,
    restrictedUnit_isProbability.univ_eq_one, ENNReal.one_mul]

@[trust_claim] theorem select_measurable :
    MeasurableMap (Space.product borel borel)
      (Space.sum (Space.discrete Unit) (Space.product borel borel)) select := by
  classical
  exact MeasurableMap.ite disk_measurable (MeasurableMap.inr _ _)
    (MeasurableMap.constant _ _ (Sum.inl ()))

/-! ### The law side

A reading of the proposalAttempt draws the proposal law and tags it with the disk test,
so its accepted part is the proposal law on the disk. Readings are Prop-valued,
so every reading of one program has the same kernel. -/

open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- The untransformed disk proposal is safe on every environment. -/
@[trust_claim] theorem proposalAttempt_safe : Meaning.Safe proposalAttempt Set.univ :=
  Meaning.Safe.build proposalAttempt (.sum .unit pointOrder)

/-- Every reading of the two draws is the unit square. -/
@[trust_claim] theorem unitPair_kernel
    (u : FirstOrderInterpretation emptyEnvironment pointOrder unitPair) :
    u.kernel () = unitSquare.map pointLift pointLift_measurable := by
  refine (FirstOrderInterpretation.kernel_bind_apply (.real .all) u
      (FirstOrderInterpretation.bind (a := .real .all) uniformRealSource_reading
        (FirstOrderInterpretation.ret rfl))
      ()).trans
    ?_
  erw [uniformReal_lift]
  change _ = unitSquare.map (fun point => (Carrier.Stock.Real.realLift point.1, Carrier.Stock.Real.realLift point.2))
    (Space.product_map Carrier.Stock.Real.realLift_measurable Carrier.Stock.Real.realLift_measurable)
  rw [unitSquare,
    Measure.prod_map restrictedUnit restrictedUnit
      (Measure.SFinite.ofFinite restrictedUnit_isProbability.to_finite) Carrier.Stock.Real.realLift
      Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable
      Carrier.Stock.Real.realLift_measurable]
  change (restrictedUnit.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable).bind _ =
    (restrictedUnit.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable).bind _
  apply congrArg (Measure.bind
    (restrictedUnit.map Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable))
  apply Kernel.ext
  intro first
  rw [Kernel.precomp_apply]
  refine (FirstOrderInterpretation.kernel_bind_ret (Γ := [.real .all]) (.real .all) (pure := rfl)
      (i := _) (k := FirstOrderInterpretation.ret rfl) (ρ := (first, ())) (measurable := by
        simp only [phrase_eval, Var.get]
        exact Space.pair_measurable (MeasurableMap.constant _ _ first)
          (MeasurableMap.identity _))).trans ?_
  erw [uniformReal_lift]
  simp only [phrase_eval, Var.get] <;> rfl

/-- Every reading of the proposal is the proposal law. -/
@[trust_claim] theorem proposal_kernel
    (p : FirstOrderInterpretation emptyEnvironment pointOrder proposal) :
    p.kernel () = proposalLaw.map pointLift pointLift_measurable := by
  refine (FirstOrderInterpretation.kernel_bind_ret pointOrder (pure := rfl) (i := p)
      (k := FirstOrderInterpretation.ret rfl) (ρ := ())
      (squarePoint_measurable.comp (Space.pair_measurable (MeasurableMap.identity pointOrder.space)
        (MeasurableMap.constant pointOrder.space (Space.discrete Unit) ())))).trans
    ?_
  rw [unitPair_kernel, Measure.map_comp, proposalLaw, Measure.map_comp]
  congr 1
  funext sampled
  apply Prod.ext <;>
    apply Subtype.ext <;>
    simp [squarePoint, phrase_eval, Var.get, pointLift, Carrier.Stock.Real.realLift, BinaryOp.eval,
      LiteralForm.denote, squareMap, base, ofRat_one]

/-- Every reading of the proposalAttempt tags the proposal law with the exact disk predicate. -/
@[trust_claim] theorem rawAttempt_kernel
    (a : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) proposalAttempt) :
    a.kernel () =
      (proposalLaw.map select select_measurable).map attemptLift attemptLift_measurable := by
  have measured : MeasurableMap pointOrder.space
      (.sum .unit pointOrder : FirstOrder (.sum .unit pointType)).space
      (fun point => gate.eval base rfl (point, ())) :=
    gate_measurable.comp (Space.pair_measurable (MeasurableMap.identity pointOrder.space)
      (MeasurableMap.constant pointOrder.space (Space.discrete Unit) ()))
  refine (FirstOrderInterpretation.kernel_bind_ret pointOrder (pure := rfl) (i := a)
      (k := FirstOrderInterpretation.ret rfl) (ρ := ()) measured).trans
    ?_
  rw [proposal_kernel, Measure.map_comp, Measure.map_comp]
  congr 1
  exact funext gate_eval

/-- Every reading of the proposalAttempt accepts exactly the proposal law on the disk. -/
@[trust_claim] theorem rawAttempt_acceptedLaw
    (a : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) proposalAttempt) :
    Kernel.accepted a.kernel () =
      (proposalLaw.restrict disk).map pointLift pointLift_measurable := by
  unfold Kernel.accepted
  rw [Kernel.comap_apply, rawAttempt_kernel]
  apply Measure.ext
  intro region measurable
  erw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit)
      pointOrder.space).image_measurable region measurable),
    Measure.map_apply _ _ _ (attemptLift_measurable
      ((MeasurableEmbedding.inr (Space.discrete Unit) pointOrder.space).image_measurable
        region measurable)),
    Measure.map_apply _ _ _ measurable,
    Measure.restrict_apply _ _ (pointLift_measurable measurable)]
  apply congrArg proposalLaw
  apply Set.ext
  intro point
  classical
  by_cases inside : disk point <;>
    simp [Set.preimage, Set.image, Set.inter, select, inside, attemptLift]

/-- A bounded proposal reports exhaustion as a value, so it promotes at every
budget, including zero and an always-rejecting execution prefix. -/
@[trust_claim] theorem acceptedPoint_safe (count : Nat) :
    Meaning.Safe (acceptedPoint count) Set.univ :=
  Meaning.Safe.promote_retryWithin (.nat count) proposalAttempt (Meaning.Safe.nat count)
    proposalAttempt_safe

/-- Promotion leaves the bounded proposal's raw finite-prefix kernel intact. -/
@[trust_claim] theorem acceptedPoint_kernel {count : Nat}
    (r : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) (acceptedPoint count))
    (a : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) proposalAttempt) :
    r.kernel () = (FirstOrderInterpretation.retryWithinAt (o := pointOrder) count a).kernel () :=
  FirstOrderInterpretation.kernel_promote_apply r
    (FirstOrderInterpretation.retryWithinAt (o := pointOrder) count a) ()

/-- Every safe bounded reading accepts exactly the finite prefix of the disk
proposal. No positivity premise or budget restriction is needed. -/
@[trust_claim] theorem acceptedPoint_accepted {count : Nat}
    (r : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) (acceptedPoint count))
    (a : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) proposalAttempt) :
    Kernel.accepted r.kernel () =
      Kernel.prefixApproximant
        (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
        (Kernel.accepted a.kernel) count () := by
  unfold Kernel.accepted
  rw [Kernel.comap_apply, acceptedPoint_kernel r a]
  exact FirstOrderInterpretation.accepted_retryWithinAt (o := pointOrder) count a ()

/-- Every safe bounded reading keeps exhaustion observable, with rejection
mass raised to the supplied source budget. -/
@[trust_claim] theorem acceptedPoint_exhaustedLaw {count : Nat}
    (r : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) (acceptedPoint count))
    (a : FirstOrderInterpretation emptyEnvironment (.sum .unit pointOrder) proposalAttempt) :
    r.kernel () (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (Kernel.rejection a.kernel ()) count := by
  rw [acceptedPoint_kernel r a]
  refine (FirstOrderInterpretation.retryWithin_exhausted (o := pointOrder)
      (FirstOrderInterpretation.retryWithinAt (o := pointOrder) count a) a (Meaning.Safe.nat count)
      ()).trans
    ?_
  rw [Meaning.Safe.Rules.nat_apply]

end RePPL.Distributions.Normal.Polar.Proposal
