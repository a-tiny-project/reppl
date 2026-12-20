module

public import RePPL.Ch.Carrier.Kernel.Marginal
public import RePPL.Ch.Carrier.Space
public import RePPL.Ch.Carrier.Uniform
public import RePPL.Ch.Carrier.Reduce
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Integral.Real
public import Probability.Measure.Real.Interval
public import Probability.Real.Construction.Dedekind.AdditiveSelection
public import Probability.Real.Construction.Dedekind.MultiplicativeSelection
public import Probability.Real.Construction.Dedekind.Selection
public import Probability.Real.Nonnegative.Embedding
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction

namespace GradedKernel

variable {carrier result : Type} {source : Space carrier} {target : Space result}

private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.finite_zero :
    ENNReal.finite (NNReal.ofRat 0 (by decide)) = ENNReal.zero :=
  congrArg ENNReal.finite NNReal.ofRat_zero

private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_product_nnreal_fold
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (input : carrier) (function : result → NNReal)
    (functionMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (function value)) :
    (indices : List (Syntax.Type.Shape.Index shape)) →
      lintegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input) (fun table =>
          ENNReal.finite (indices.foldr
            (fun index total => NNReal.add (function (table index)) total)
            (NNReal.ofRat 0 (by decide)))) =
        indices.foldr
          (fun index total =>
            ENNReal.add
              (lintegral ((family index).kernel input) fun value => ENNReal.finite (function value))
              total)
          (ENNReal.finite (NNReal.ofRat 0 (by decide)))
  | [] => by
      change lintegral _ (fun _ => ENNReal.finite (NNReal.ofRat 0 (by decide))) = _
      rw [lintegral_const,
        ((Carrier.Kernel.GradedKernel.product shape family).probability rfl input).univ_eq_one,
        ENNReal.mul_one]
      rfl
  | index :: rest => by
      have valueMeasurable : MeasurableMap target (Probability.Measure.Real.nonnegativeBorel)
          function := Carrier.Space.nnreal_measurable functionMeasurable
      have coordinateMeasurable : ∀ other : Syntax.Type.Shape.Index shape,
          MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => target)
            (Probability.Measure.Real.nonnegativeBorel) fun table =>
              function (table other) := fun other =>
                MeasurableMap.comp valueMeasurable
                  (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target)
                    other)
      have restMeasurable : MeasurableMap (Space.pi fun _ : Syntax.Type.Shape.Index shape => target)
          (Probability.Measure.Real.nonnegativeBorel) fun table =>
            rest.foldr (fun index total => NNReal.add (function (table index)) total)
              (NNReal.ofRat 0 (by decide)) :=
        Carrier.Space.fold_list_measurable (step := NNReal.add)
          (fun left right =>
            Carrier.Space.nnreal_measurable (ENNRealMeasurable.add
              (Carrier.Space.ennreal_of_nnreal_measurable left)
              (Carrier.Space.ennreal_of_nnreal_measurable right)))
          coordinateMeasurable (MeasurableMap.constant _ _ (NNReal.ofRat 0 (by decide))) rest
      change lintegral _ (fun table : Syntax.Type.Shape.Index shape → result =>
        ENNReal.add (ENNReal.finite (function (table index)))
        (ENNReal.finite (rest.foldr (fun index total => NNReal.add (function (table index))
          total) (NNReal.ofRat 0 (by decide))))) = _
      rw [lintegral_add _ (Carrier.Space.ennreal_of_nnreal_measurable (coordinateMeasurable index))
          (Carrier.Space.ennreal_of_nnreal_measurable restMeasurable),
        Carrier.Kernel.GradedKernel.lintegral_product_coordinate shape family index input _
          functionMeasurable,
        lintegral_product_nnreal_fold shape family input function functionMeasurable rest]
      rfl

@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_product_nnreal_sum
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (input : carrier) (function : result → NNReal)
    (functionMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (function value)) :
    lintegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input) (fun table =>
        ENNReal.finite
          (Carrier.Base.base.reduceAt .sum .nonneg rfl fun index => function (table index))) =
      Syntax.Type.Shape.fold ENNReal.add ENNReal.zero fun index =>
        lintegral ((family index).kernel input) fun value => ENNReal.finite (function value) := by
  have folded := Carrier.Kernel.GradedKernel.lintegral_product_nnreal_fold shape family input
    function functionMeasurable (Syntax.Type.Shape.enumerate shape)
  rw [Carrier.Kernel.GradedKernel.finite_zero] at folded
  exact folded

@[trust_claim] theorem
    _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.hasRealIntegral_product_coordinate
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (index : Syntax.Type.Shape.Index shape) (input : carrier) {function : result → Carrier}
    {value : Carrier} (integral : HasRealIntegral ((family index).kernel input) function value) :
    HasRealIntegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
      (fun table => function (table index)) value := by
  obtain ⟨parts, same⟩ := integral
  refine ⟨{ positive := fun table => parts.positive (table index)
            negative := fun table => parts.negative (table index)
            positive_measurable := ENNRealMeasurable.comp
              (map := fun value => ENNReal.finite (parts.positive value)) parts.positive_measurable
              (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target) index)
            negative_measurable := ENNRealMeasurable.comp
              (map := fun value => ENNReal.finite (parts.negative value)) parts.negative_measurable
              (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target) index)
            decomposition := fun table => parts.decomposition (table index)
            positiveMass := parts.positiveMass
            negativeMass := parts.negativeMass
            positive_integral :=
              (Carrier.Kernel.GradedKernel.lintegral_product_coordinate shape family index input _
                  parts.positive_measurable).trans
                parts.positive_integral
            negative_integral :=
              (Carrier.Kernel.GradedKernel.lintegral_product_coordinate shape family index input _
                  parts.negative_measurable).trans
                parts.negative_integral }, same⟩

private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.hasRealIntegral_product_real_fold
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (input : carrier) {function : result → Carrier}
    {values : Syntax.Type.Shape.Index shape → Carrier}
    (integrals : ∀ index, HasRealIntegral ((family index).kernel input) function (values index)) :
    (indices : List (Syntax.Type.Shape.Index shape)) →
      HasRealIntegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
        (fun table =>
          indices.foldr (fun index total => Carrier.Base.base.add (function (table index)) total)
            Dedekind.zero)
        (indices.foldr (fun index total => Carrier.Base.base.add (values index) total)
          Dedekind.zero)
  | [] =>
      ⟨IntegralParts.const
          ((Carrier.Kernel.GradedKernel.product shape family).probability rfl input) Dedekind.zero,
        IntegralParts.const_value _ _⟩
  | index :: rest =>
      HasRealIntegral.add
        (Carrier.Kernel.GradedKernel.hasRealIntegral_product_coordinate shape family index input
          (integrals index))
        (hasRealIntegral_product_real_fold shape family input integrals rest)

@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.hasRealIntegral_product_real_sum
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (input : carrier) {function : result → Carrier}
    {values : Syntax.Type.Shape.Index shape → Carrier}
    (integrals : ∀ index, HasRealIntegral ((family index).kernel input) function (values index)) :
    HasRealIntegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
      (fun table =>
        (Carrier.Base.base.reduceAt .sum .all rfl fun index =>
          ⟨function (table index), trivial⟩).val)
      (Carrier.Base.base.reduceAt .sum .all rfl fun index => ⟨values index, trivial⟩).val := by
  have folded := Carrier.Kernel.GradedKernel.hasRealIntegral_product_real_fold shape family input
    integrals (Syntax.Type.Shape.enumerate shape)
  simp only [Carrier.Base.base] at folded
  simpa only [Carrier.Reduce.realReduce_sum_eq_listSum,
    ← Syntax.Type.Shape.fold_eq_listSum Dedekind.additiveLaws, Syntax.Type.Shape.fold] using folded

private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.mul_sub_sub (a b c d : Carrier) :
    Carrier.Base.base.mul (Dedekind.sub a b) (Dedekind.sub c d) =
      Dedekind.sub (Dedekind.add (Carrier.Base.base.mul a c) (Carrier.Base.base.mul b d))
        (Dedekind.add (Carrier.Base.base.mul a d) (Carrier.Base.base.mul b c)) := by
  change Dedekind.mul (Dedekind.sub a b) (Dedekind.sub c d) =
    Dedekind.sub (Dedekind.add (Dedekind.mul a c) (Dedekind.mul b d))
      (Dedekind.add (Dedekind.mul a d) (Dedekind.mul b c))
  have negate : ∀ x y : Carrier,
      Dedekind.neg (Dedekind.add x y) = Dedekind.add (Dedekind.neg x) (Dedekind.neg y) := fun x y =>
        Dedekind.additive.group.neg_add_distrib x y
  have mulNeg : ∀ x y : Carrier,
      Dedekind.mul x (Dedekind.neg y) = Dedekind.neg (Dedekind.mul x y) := fun x y =>
        Dedekind.multiplicativeSelection.ring.mul_neg x y
  have negMul : ∀ x y : Carrier,
      Dedekind.mul (Dedekind.neg x) y = Dedekind.neg (Dedekind.mul x y) := fun x y => by
    rw [Dedekind.mul_comm, mulNeg, Dedekind.mul_comm]
  have addMul : ∀ x y z : Carrier,
      Dedekind.mul (Dedekind.add x y) z =
        Dedekind.add (Dedekind.mul x z) (Dedekind.mul y z) := fun x y z => by
    rw [Dedekind.mul_comm, Dedekind.mul_add, Dedekind.mul_comm z x, Dedekind.mul_comm z y]
  simp only [Dedekind.sub_eq_add_neg, Dedekind.mul_add, addMul, mulNeg, negMul, Dedekind.neg_neg,
    negate, Dedekind.mul_comm b c]
  simp only [Dedekind.add_assoc, Dedekind.add_comm, Dedekind.add_left_comm]

private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_product_pair_mass
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    {first second : Syntax.Type.Shape.Index shape} (distinct : first ≠ second) (input : carrier)
    {left right : result → NNReal} {leftMass rightMass : NNReal}
    (leftMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (left value))
    (rightMeasurable : ENNRealMeasurable target fun value => ENNReal.finite (right value))
    (leftIntegral : lintegral ((family first).kernel input)
        (fun value => ENNReal.finite (left value)) = ENNReal.finite leftMass)
    (rightIntegral : lintegral ((family second).kernel input)
        (fun value => ENNReal.finite (right value)) = ENNReal.finite rightMass) :
    lintegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
        (fun table => ENNReal.finite (NNReal.mul (left (table first)) (right (table second)))) =
      ENNReal.finite (NNReal.mul leftMass rightMass) := by
  have joint : ENNRealMeasurable (Space.product target target) fun pair : result × result =>
    ENNReal.mul (ENNReal.finite (left pair.1)) (ENNReal.finite (right pair.2)) :=
    (ENNRealMeasurable.comp (map := fun value => ENNReal.finite (left value)) leftMeasurable
        (Space.first_measurable _ _)).mul
      (ENNRealMeasurable.comp (map := fun value => ENNReal.finite (right value)) rightMeasurable
        (Space.second_measurable _ _))
  change lintegral _ (fun table : Syntax.Type.Shape.Index shape → result =>
    (fun pair : result × result =>
      ENNReal.mul (ENNReal.finite (left pair.1)) (ENNReal.finite (right pair.2)))
      (table first, table second)) = _
  rw [Carrier.Kernel.GradedKernel.lintegral_product_pair shape family first second distinct input _
      joint]
  have inner : ∀ value,
      lintegral ((family second).kernel input)
          (fun other => ENNReal.mul (ENNReal.finite (left value)) (ENNReal.finite (right other))) =
        ENNReal.mul (ENNReal.finite rightMass) (ENNReal.finite (left value)) := fun value => by
    rw [lintegral_smul _ _ rightMeasurable, rightIntegral, ENNReal.mul_comm]
  refine (lintegral_congr _ inner).trans ?_
  rw [lintegral_smul _ _ leftMeasurable, leftIntegral, ENNReal.mul_comm]
  rfl

@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.hasRealIntegral_product_pair_mul
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    {first second : Syntax.Type.Shape.Index shape} (distinct : first ≠ second) (input : carrier)
    {left right : result → Carrier} {leftValue rightValue : Carrier}
    (leftIntegral : HasRealIntegral ((family first).kernel input) left leftValue)
    (rightIntegral : HasRealIntegral ((family second).kernel input) right rightValue) :
    HasRealIntegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
      (fun table => Carrier.Base.base.mul (left (table first)) (right (table second)))
      (Carrier.Base.base.mul leftValue rightValue) := by
  obtain ⟨leftParts, leftSame⟩ := leftIntegral
  obtain ⟨rightParts, rightSame⟩ := rightIntegral
  have reading : ∀ {parts : result → NNReal} (index : Syntax.Type.Shape.Index shape),
      ENNRealMeasurable target (fun value => ENNReal.finite (parts value)) →
        ENNRealMeasurable (Space.pi fun _ : Syntax.Type.Shape.Index shape => target) fun table =>
          ENNReal.finite (parts (table index)) := fun {parts} index measurable =>
            ENNRealMeasurable.comp (map := fun value => ENNReal.finite (parts value)) measurable
              (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target) index)
  have pairing : ∀ {one other : result → NNReal},
      ENNRealMeasurable target (fun value => ENNReal.finite (one value)) →
        ENNRealMeasurable target (fun value => ENNReal.finite (other value)) →
        ENNRealMeasurable (Space.pi fun _ : Syntax.Type.Shape.Index shape => target) fun table =>
          ENNReal.finite (NNReal.mul (one (table first))
            (other (table second))) := fun oneMeasurable otherMeasurable =>
              (reading first oneMeasurable).mul (reading second otherMeasurable)
  refine ⟨{ positive := fun table =>
              NNReal.add
                (NNReal.mul (leftParts.positive (table first)) (rightParts.positive (table second)))
                (NNReal.mul (leftParts.negative (table first)) (rightParts.negative (table second)))
            negative := fun table =>
              NNReal.add
                (NNReal.mul (leftParts.positive (table first)) (rightParts.negative (table second)))
                (NNReal.mul (leftParts.negative (table first)) (rightParts.positive (table second)))
            positive_measurable :=
              (pairing leftParts.positive_measurable rightParts.positive_measurable).add
                (pairing leftParts.negative_measurable rightParts.negative_measurable)
            negative_measurable :=
              (pairing leftParts.positive_measurable rightParts.negative_measurable).add
                (pairing leftParts.negative_measurable rightParts.positive_measurable)
            decomposition := fun table => by
              rw [leftParts.decomposition, rightParts.decomposition,
                Carrier.Kernel.GradedKernel.mul_sub_sub]
              rfl
            positiveMass := NNReal.add (NNReal.mul leftParts.positiveMass rightParts.positiveMass)
              (NNReal.mul leftParts.negativeMass rightParts.negativeMass)
            negativeMass := NNReal.add (NNReal.mul leftParts.positiveMass rightParts.negativeMass)
              (NNReal.mul leftParts.negativeMass rightParts.positiveMass)
            positive_integral := by
              change lintegral _ (fun table : Syntax.Type.Shape.Index shape → result => ENNReal.add
                (ENNReal.finite (NNReal.mul (leftParts.positive (table first))
                  (rightParts.positive (table second))))
                (ENNReal.finite (NNReal.mul (leftParts.negative (table first))
                  (rightParts.negative (table second))))) = _
              rw [lintegral_add _
                  (pairing leftParts.positive_measurable rightParts.positive_measurable)
                  (pairing leftParts.negative_measurable rightParts.negative_measurable),
                Carrier.Kernel.GradedKernel.lintegral_product_pair_mass shape family distinct input
                  leftParts.positive_measurable rightParts.positive_measurable
                  leftParts.positive_integral rightParts.positive_integral,
                Carrier.Kernel.GradedKernel.lintegral_product_pair_mass shape family distinct input
                  leftParts.negative_measurable rightParts.negative_measurable
                  leftParts.negative_integral rightParts.negative_integral]
              rfl
            negative_integral := by
              change lintegral _ (fun table : Syntax.Type.Shape.Index shape → result => ENNReal.add
                (ENNReal.finite (NNReal.mul (leftParts.positive (table first))
                  (rightParts.negative (table second))))
                (ENNReal.finite (NNReal.mul (leftParts.negative (table first))
                  (rightParts.positive (table second))))) = _
              rw [lintegral_add _
                  (pairing leftParts.positive_measurable rightParts.negative_measurable)
                  (pairing leftParts.negative_measurable rightParts.positive_measurable),
                Carrier.Kernel.GradedKernel.lintegral_product_pair_mass shape family distinct input
                  leftParts.positive_measurable rightParts.negative_measurable
                  leftParts.positive_integral rightParts.negative_integral,
                Carrier.Kernel.GradedKernel.lintegral_product_pair_mass shape family distinct input
                  leftParts.negative_measurable rightParts.positive_measurable
                  leftParts.negative_integral rightParts.positive_integral]
              rfl }, ?_⟩
  rw [← leftSame, ← rightSame]
  exact (Carrier.Kernel.GradedKernel.mul_sub_sub _ _ _ _).symm

end GradedKernel

end RePPL.Ch.Semantics
