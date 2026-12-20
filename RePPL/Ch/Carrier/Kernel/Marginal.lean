module

public import RePPL.Ch.Syntax.Shape
public import RePPL.Ch.Carrier.Kernel.Rows
public import Probability.Measure.Extended.Basic
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Integral.Lebesgue.Transport
public import Probability.Measure.Kernel.Measurable
public import Probability.Measure.Kernel.Product
public import Probability.Measure.Kernel.Product.Finite
meta import Trust.Claim

@[expose] public section

/-! # Marginals of a shaped product kernel

`GradedKernel.product shape factors` is the law a `vmap` denotes, folded out of
the binary `pair`. Reading one coordinate of a probability-graded product is
reading that coordinate's own factor (`lintegral_product_coordinate`), and
reading two distinct coordinates is reading the two factors independently, one
integral inside the other (`lintegral_product_pair`). A product of Diracs is
the Dirac at the table of their points at every grade (`product_dirac`). Each
step is a pushforward, a Tonelli exchange, or the constant integral against a
probability factor.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Probability.Measure Probability.Real

namespace GradedKernel

variable {carrier result : Type} {source : Space carrier} {target : Space result}

/-- A factor of a probability-graded product integrates a constant to itself. -/
private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_const_of_probability
    (graded : Carrier.Kernel.GradedKernel source target .prob) (input : carrier) (value : ENNReal) :
    lintegral (graded.kernel input) (fun _ => value) = value := by
  rw [lintegral_const, (graded.probability rfl input).univ_eq_one, ENNReal.mul_one]

/-- Fixing the first argument of a measurable function of two values leaves a
measurable function of the second. -/
private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.section_measurable
    {function : result × result → ENNReal}
    (functionMeasurable : ENNRealMeasurable (Space.product target target) function)
    (value : result) : ENNRealMeasurable target (fun other => function (value, other)) := by
  have composed := ENNRealMeasurable.comp functionMeasurable
    (Space.pair_measurable (MeasurableMap.constant target target value)
      (MeasurableMap.identity target))
  exact composed

/-- Two iterated integrals against s-finite measures may be taken in either order. -/
private theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_exchange {other : Type}
    {between : Space other} (outer : Measure target) (inner : Measure between)
    (outerFinite : Measure.SFinite outer) (innerFinite : Measure.SFinite inner)
    {function : result × other → ENNReal}
    (functionMeasurable : ENNRealMeasurable (Space.product target between) function) :
    lintegral outer (fun value => lintegral inner (fun second => function (value, second))) =
      lintegral inner (fun second => lintegral outer (fun value => function (value, second))) :=
  (lintegral_prod outer inner innerFinite functionMeasurable).symm.trans
    (lintegral_prod_symm outer inner outerFinite innerFinite functionMeasurable)

/-- Reading one coordinate of a finite-extent product reads that coordinate's
factor. Every other factor integrates a constant, and at the probability grade
that constant is returned unchanged. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_finProduct_coordinate :
    (extent : Nat) →
      (family : Fin extent → Carrier.Kernel.GradedKernel source target .prob) →
      (coordinate : Fin extent) →
      (input : carrier) →
      (function : result → ENNReal) →
      ENNRealMeasurable target function →
      lintegral ((Carrier.Kernel.GradedKernel.finProduct extent family).kernel input)
          (fun table => function (table coordinate)) =
        lintegral ((family coordinate).kernel input) function
  | 0, _, coordinate, _, _, _ => coordinate.elim0
  | extent + 1, family, coordinate, input, function, functionMeasurable => by
      have coordinateMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin (extent + 1) => target)
          (fun table => function (table coordinate)) :=
        ENNRealMeasurable.comp functionMeasurable
          (Space.coordinate_measurable (fun _ : Fin (extent + 1) => target) coordinate)
      rw [Carrier.Kernel.GradedKernel.finProduct_succ_apply,
        lintegral_map _ _ (Carrier.Kernel.GradedKernel.cons_measurable target extent)
          coordinateMeasurable]
      have productMeasurable : ENNRealMeasurable
          (Space.product target (Space.pi fun _ : Fin extent => target))
          (fun pair => function (Fin.cases pair.1 pair.2 coordinate)) := by
        have composed := ENNRealMeasurable.comp coordinateMeasurable
          (Carrier.Kernel.GradedKernel.cons_measurable target extent)
        exact composed
      induction coordinate using Fin.cases with
      | zero =>
          rw [lintegral_prod _ _ _ productMeasurable]
          apply lintegral_congr
          intro value
          exact Carrier.Kernel.GradedKernel.lintegral_const_of_probability
            (Carrier.Kernel.GradedKernel.finProduct extent fun position => family position.succ)
            input (function value)
      | succ position =>
          rw [lintegral_prod_symm _ _ ((family 0).sfinite.measure input) _ productMeasurable]
          rw [← lintegral_finProduct_coordinate extent (fun position => family position.succ)
              position input function functionMeasurable]
          apply lintegral_congr
          intro table
          exact Carrier.Kernel.GradedKernel.lintegral_const_of_probability (family 0) input
            (function (table position))

/-- Reading two distinct coordinates of a finite-extent product reads their two
factors independently. The head factor either supplies one of the two
coordinates, and the tail reduces to one coordinate, or it supplies neither and
integrates away. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_finProduct_pair :
    (extent : Nat) →
      (family : Fin extent → Carrier.Kernel.GradedKernel source target .prob) →
      (first second : Fin extent) →
      first ≠ second →
      (input : carrier) →
      (function : result × result → ENNReal) →
      ENNRealMeasurable (Space.product target target) function →
      lintegral ((Carrier.Kernel.GradedKernel.finProduct extent family).kernel input)
          (fun table => function (table first, table second)) =
        lintegral ((family first).kernel input) (fun value =>
          lintegral ((family second).kernel input) (fun other => function (value, other)))
  | 0, _, first, _, _, _, _, _ => first.elim0
  | extent + 1, family, first, second, distinct, input, function, functionMeasurable => by
      have pairMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin (extent + 1) => target)
          (fun table => function (table first, table second)) :=
        ENNRealMeasurable.comp functionMeasurable
          (Space.pair_measurable
            (Space.coordinate_measurable (fun _ : Fin (extent + 1) => target) first)
            (Space.coordinate_measurable (fun _ : Fin (extent + 1) => target) second))
      rw [Carrier.Kernel.GradedKernel.finProduct_succ_apply,
        lintegral_map _ _ (Carrier.Kernel.GradedKernel.cons_measurable target extent)
          pairMeasurable]
      have productMeasurable : ENNRealMeasurable
          (Space.product target (Space.pi fun _ : Fin extent => target)) (fun pair =>
            function (Fin.cases pair.1 pair.2 first, Fin.cases pair.1 pair.2 second)) := by
        have composed := ENNRealMeasurable.comp pairMeasurable
          (Carrier.Kernel.GradedKernel.cons_measurable target extent)
        exact composed
      induction first using Fin.cases with
      | zero =>
          induction second using Fin.cases with
          | zero => exact absurd rfl distinct
          | succ second =>
              rw [lintegral_prod _ _ _ productMeasurable]
              apply lintegral_congr
              intro value
              exact Carrier.Kernel.GradedKernel.lintegral_finProduct_coordinate extent
                (fun position => family position.succ) second input
                (fun other => function (value, other))
                (Carrier.Kernel.GradedKernel.section_measurable functionMeasurable value)
      | succ first =>
          induction second using Fin.cases with
          | zero =>
              rw [lintegral_prod _ _ _ productMeasurable]
              have swappedMeasurable : ENNRealMeasurable (Space.product target target)
                  (fun pair => function (pair.2, pair.1)) :=
                ENNRealMeasurable.comp functionMeasurable (Space.swap_measurable target target)
              refine (lintegral_congr _ fun value => ?_).trans
                (Carrier.Kernel.GradedKernel.lintegral_exchange ((family 0).kernel input)
                  ((family first.succ).kernel input) ((family 0).sfinite.measure input)
                  ((family first.succ).sfinite.measure input) swappedMeasurable)
              exact Carrier.Kernel.GradedKernel.lintegral_finProduct_coordinate extent
                (fun position => family position.succ) first input
                (fun other => function (other, value))
                (Carrier.Kernel.GradedKernel.section_measurable swappedMeasurable value)
          | succ second =>
              rw [lintegral_prod_symm _ _ ((family 0).sfinite.measure input) _ productMeasurable]
              rw [← lintegral_finProduct_pair extent (fun position => family position.succ) first
                  second (fun equal => distinct (congrArg Fin.succ equal)) input function
                  functionMeasurable]
              apply lintegral_congr
              intro table
              exact Carrier.Kernel.GradedKernel.lintegral_const_of_probability (family 0) input
                (function (table first, table second))

/-- Reading one entry of the shaped product `vmap` denotes reads that entry's
factor. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_product_coordinate
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (index : Syntax.Type.Shape.Index shape) (input : carrier) (function : result → ENNReal)
    (functionMeasurable : ENNRealMeasurable target function) :
    lintegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
        (fun table => function (table index)) = lintegral ((family index).kernel input) function := by
  rw [Carrier.Kernel.GradedKernel.product_flat, lintegral_map _ _ _
    (ENNRealMeasurable.comp functionMeasurable
      (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target) index))]
  exact (Carrier.Kernel.GradedKernel.lintegral_finProduct_coordinate (Syntax.Type.Shape.size shape) _
    (Syntax.Type.Shape.position shape index) input function functionMeasurable).trans
      (by rw [Syntax.Type.Shape.unposition_position])

/-- Reading two distinct entries of the shaped product `vmap` denotes reads
their two factors independently. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.lintegral_product_pair
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target .prob)
    (first second : Syntax.Type.Shape.Index shape) (distinct : first ≠ second) (input : carrier)
    (function : result × result → ENNReal)
    (functionMeasurable : ENNRealMeasurable (Space.product target target) function) :
    lintegral ((Carrier.Kernel.GradedKernel.product shape family).kernel input)
        (fun table => function (table first, table second)) =
      lintegral ((family first).kernel input) (fun value =>
        lintegral ((family second).kernel input) (fun other => function (value, other))) := by
  rw [Carrier.Kernel.GradedKernel.product_flat, lintegral_map _ _ _
    (ENNRealMeasurable.comp functionMeasurable
      (Space.pair_measurable
        (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target) first)
        (Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => target) second)))]
  exact (Carrier.Kernel.GradedKernel.lintegral_finProduct_pair (Syntax.Type.Shape.size shape) _
    (Syntax.Type.Shape.position shape first) (Syntax.Type.Shape.position shape second)
    (fun equal => distinct (by
      rw [← Syntax.Type.Shape.unposition_position shape first, equal, Syntax.Type.Shape.unposition_position]))
    input function functionMeasurable).trans
      (by rw [Syntax.Type.Shape.unposition_position, Syntax.Type.Shape.unposition_position])

/-- A finite product whose factors are Diracs at one input is the Dirac at the
tuple of their points. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.finProduct_dirac
    {grade : Syntax.Type.Grade} :
    (extent : Nat) →
      (family : Fin extent → Carrier.Kernel.GradedKernel source target grade) →
      {input : carrier} →
      {points : Fin extent → result} →
      (∀ coordinate, (family coordinate).kernel input = Measure.dirac target (points coordinate)) →
      (Carrier.Kernel.GradedKernel.finProduct extent family).kernel input =
        Measure.dirac (Space.pi fun _ : Fin extent => target) points
  | 0, _, _, _, _ => by
      change Measure.dirac _ (fun coordinate : Fin 0 => coordinate.elim0) = _
      exact congrArg _ (funext fun coordinate => coordinate.elim0)
  | extent + 1, family, input, points, factors => by
      change (Kernel.map ((family 0).pair _).kernel _ _) input = _
      rw [Kernel.map_apply, Carrier.Kernel.GradedKernel.pair_apply,
        Kernel.prod_eq_dirac (factors 0)
          (finProduct_dirac extent _ (points := fun coordinate => points coordinate.succ)
            fun coordinate => factors coordinate.succ),
        Measure.map_dirac]
      exact congrArg _ (funext fun coordinate => by cases coordinate using Fin.cases <;> rfl)

/-- A shaped product whose factors are Diracs at one input is the Dirac at the
table of their points. -/
@[trust_claim] theorem _root_.RePPL.Ch.Carrier.Kernel.GradedKernel.product_dirac
    {grade : Syntax.Type.Grade} (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → Carrier.Kernel.GradedKernel source target grade)
    {input : carrier} {points : Syntax.Type.Shape.Index shape → result}
    (factors : ∀ index, (family index).kernel input = Measure.dirac target (points index)) :
    (Carrier.Kernel.GradedKernel.product shape family).kernel input =
      Measure.dirac (Space.pi fun _ : Syntax.Type.Shape.Index shape => target) points := by
  rw [Carrier.Kernel.GradedKernel.product_flat,
    Carrier.Kernel.GradedKernel.finProduct_dirac (Syntax.Type.Shape.size shape) _
      (points := fun place => points (Syntax.Type.Shape.unposition shape place))
      fun place => factors (Syntax.Type.Shape.unposition shape place),
    Measure.map_dirac]
  exact congrArg _ (funext fun index => congrArg points (Syntax.Type.Shape.unposition_position shape index))

end GradedKernel

end RePPL.Ch.Semantics
