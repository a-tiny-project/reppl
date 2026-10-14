import RePPL.Ch.Semantics.Interpretation
import Problib.Measure.Kernel.Product
import Problib.Measure.Kernel.Product.Finite
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Marginals of the product kernel a `vmap` denotes.

`Meaning.vmap` builds its law as `GradedKernel.product shape factors`, folded
out of the binary `pair`. An estimator over a vectorized sampler reads that law
one coordinate at a time: an unbiasedness argument integrates a function of one
coordinate, and a variance argument integrates a function of two. Neither can
be done through the fold as written, because the fold's intermediate stages
live at product spaces over `Fin` that no Church type names.

The identities below close that gap. Reading one coordinate of the product is
reading that coordinate's own factor, and reading two distinct coordinates is
reading the two factors independently, one integral inside the other. Both are
stated as integral identities, because that is the form an estimator argument
uses. `lintegral_prod` turns the iterated form into an integral against
`Measure.prod` when a caller wants the joint measure itself.

Problib needed no addition. `GradedKernel.pair_apply` already identifies a
pair with `Measure.prod`, and Problib already proves Tonelli for it, so
every step here is a pushforward, a Tonelli exchange, or the constant integral
against a probability factor. The probability grade is where the other factors
integrate away to one, and the identities are false without it: at `.sfin` a
factor may carry mass other than one and it does not cancel.

A `vmap` whose body is deterministic at every entry is deterministic
(`vmap_dirac`): a product of Diracs is the Dirac at the table of their points,
by Problib's `prod_eq_dirac` at each stage of the fold. This holds at every
grade, since a Dirac has mass one.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Real

namespace GradedKernel

variable {carrier result : Type} {source : Space carrier} {target : Space result}

/-- A factor of a probability-graded product integrates a constant to itself. -/
private theorem lintegral_const_of_probability
    (graded : GradedKernel source target .prob) (input : carrier) (value : ENNReal) :
    lintegral (graded.kernel input) (fun _ => value) = value := by
  rw [lintegral_const, (graded.probability rfl input).univ_eq_one, ENNReal.mul_one]

/-- Fixing the first argument of a measurable function of two values leaves a
measurable function of the second. -/
private theorem section_measurable {function : result × result → ENNReal}
    (functionMeasurable : ENNRealMeasurable (Space.product target target) function)
    (value : result) : ENNRealMeasurable target (fun other => function (value, other)) := by
  have composed := ENNRealMeasurable.comp functionMeasurable
    (Space.pair_measurable (MeasurableMap.constant target target value)
      (MeasurableMap.identity target))
  exact composed

/-- Integrating out the second argument against an s-finite measure leaves a
measurable function of the first. -/
private theorem lintegral_section_measurable (measure : Measure target)
    (finite : Measure.SFinite measure) {function : result × result → ENNReal}
    (functionMeasurable : ENNRealMeasurable (Space.product target target) function) :
    ENNRealMeasurable target
      (fun value => lintegral measure (fun other => function (value, other))) :=
  Kernel.lintegral_measurable_joint (Kernel.const target measure)
    (Kernel.IsSFinite.const target finite) (function := fun value other => function (value, other))
    functionMeasurable

/-- Two iterated integrals against s-finite measures may be taken in either order. -/
private theorem lintegral_exchange {other : Type} {between : Space other}
    (outer : Measure target) (inner : Measure between)
    (outerFinite : Measure.SFinite outer) (innerFinite : Measure.SFinite inner)
    {function : result × other → ENNReal}
    (functionMeasurable : ENNRealMeasurable (Space.product target between) function) :
    lintegral outer (fun value => lintegral inner (fun second => function (value, second))) =
      lintegral inner (fun second => lintegral outer (fun value => function (value, second))) :=
  (lintegral_prod outer inner innerFinite functionMeasurable).symm.trans
    (lintegral_prod_symm outer inner outerFinite innerFinite functionMeasurable)

/-- A successor product is the head factor paired with the tail product, pushed
through the tuple constructor. -/
private theorem finProduct_succ_apply (extent : Nat)
    (family : Fin (extent + 1) → GradedKernel source target .prob) (input : carrier) :
    (finProduct (extent + 1) family).kernel input =
      (((family 0).pair (finProduct extent fun position => family position.succ)).kernel
        input).map (fun pair position => Fin.cases pair.1 pair.2 position)
        (cons_measurable target extent) :=
  rfl

/-- Reading one coordinate of a finite-extent product reads that coordinate's
factor. Every other factor integrates a constant, and at the probability grade
that constant is returned unchanged. -/
@[trust_claim] theorem lintegral_finProduct_coordinate :
    (extent : Nat) → (family : Fin extent → GradedKernel source target .prob) →
    (coordinate : Fin extent) → (input : carrier) → (function : result → ENNReal) →
    ENNRealMeasurable target function →
    lintegral ((finProduct extent family).kernel input)
        (fun table => function (table coordinate)) =
      lintegral ((family coordinate).kernel input) function
  | 0, _, coordinate, _, _, _ => coordinate.elim0
  | extent + 1, family, coordinate, input, function, functionMeasurable => by
    have coordinateMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin (extent + 1) => target)
        (fun table => function (table coordinate)) :=
      ENNRealMeasurable.comp functionMeasurable
        (Space.coordinate_measurable (fun _ : Fin (extent + 1) => target) coordinate)
    rw [finProduct_succ_apply,
      lintegral_map _ _ (cons_measurable target extent) coordinateMeasurable, pair_apply]
    have productMeasurable :
        ENNRealMeasurable (Space.product target (Space.pi fun _ : Fin extent => target))
          (fun pair => function (Fin.cases pair.1 pair.2 coordinate)) := by
      have composed := ENNRealMeasurable.comp coordinateMeasurable (cons_measurable target extent)
      exact composed
    induction coordinate using Fin.cases with
    | zero =>
        rw [lintegral_prod _ _ _ productMeasurable]
        apply lintegral_congr
        intro value
        exact lintegral_const_of_probability
          (finProduct extent fun position => family position.succ) input (function value)
    | succ position =>
        rw [lintegral_prod_symm _ _ ((family 0).sfinite.measure input) _ productMeasurable]
        rw [← lintegral_finProduct_coordinate extent (fun position => family position.succ)
          position input function functionMeasurable]
        apply lintegral_congr
        intro table
        exact lintegral_const_of_probability (family 0) input (function (table position))

/-- Reading two distinct coordinates of a finite-extent product reads their two
factors independently. The head factor either supplies one of the two
coordinates, and the tail reduces to one coordinate, or it supplies neither and
integrates away. -/
@[trust_claim] theorem lintegral_finProduct_pair :
    (extent : Nat) → (family : Fin extent → GradedKernel source target .prob) →
    (first second : Fin extent) → first ≠ second → (input : carrier) →
    (function : result × result → ENNReal) →
    ENNRealMeasurable (Space.product target target) function →
    lintegral ((finProduct extent family).kernel input)
        (fun table => function (table first, table second)) =
      lintegral ((family first).kernel input) (fun value =>
        lintegral ((family second).kernel input) (fun other => function (value, other)))
  | 0, _, first, _, _, _, _, _ => first.elim0
  | extent + 1, family, first, second, distinct, input, function, functionMeasurable => by
    have pairMeasurable : ENNRealMeasurable (Space.pi fun _ : Fin (extent + 1) => target)
        (fun table => function (table first, table second)) :=
      ENNRealMeasurable.comp functionMeasurable (Space.pair_measurable
        (Space.coordinate_measurable (fun _ : Fin (extent + 1) => target) first)
        (Space.coordinate_measurable (fun _ : Fin (extent + 1) => target) second))
    rw [finProduct_succ_apply, lintegral_map _ _ (cons_measurable target extent) pairMeasurable,
      pair_apply]
    have productMeasurable :
        ENNRealMeasurable (Space.product target (Space.pi fun _ : Fin extent => target))
          (fun pair => function
            (Fin.cases pair.1 pair.2 first, Fin.cases pair.1 pair.2 second)) := by
      have composed := ENNRealMeasurable.comp pairMeasurable (cons_measurable target extent)
      exact composed
    induction first using Fin.cases with
    | zero =>
        induction second using Fin.cases with
        | zero => exact absurd rfl distinct
        | succ second =>
            rw [lintegral_prod _ _ _ productMeasurable]
            apply lintegral_congr
            intro value
            exact lintegral_finProduct_coordinate extent (fun position => family position.succ)
              second input (fun other => function (value, other))
              (section_measurable functionMeasurable value)
    | succ first =>
        induction second using Fin.cases with
        | zero =>
            rw [lintegral_prod _ _ _ productMeasurable]
            have swappedMeasurable : ENNRealMeasurable (Space.product target target)
                (fun pair => function (pair.2, pair.1)) :=
              ENNRealMeasurable.comp functionMeasurable (Space.swap_measurable target target)
            refine (lintegral_congr _ fun value => ?_).trans
              (lintegral_exchange ((family 0).kernel input) ((family first.succ).kernel input)
                ((family 0).sfinite.measure input) ((family first.succ).sfinite.measure input)
                swappedMeasurable)
            exact lintegral_finProduct_coordinate extent (fun position => family position.succ)
              first input (fun other => function (other, value))
              (section_measurable swappedMeasurable value)
        | succ second =>
            rw [lintegral_prod_symm _ _ ((family 0).sfinite.measure input) _ productMeasurable]
            rw [← lintegral_finProduct_pair extent (fun position => family position.succ)
              first second (fun equal => distinct (congrArg Fin.succ equal)) input function
              functionMeasurable]
            apply lintegral_congr
            intro table
            exact lintegral_const_of_probability (family 0) input
              (function (table first, table second))

/-- A shaped product reindexes a finite product of shaped products, so an
integral over it reads each entry through the outer coordinate and then the
inner index. -/
private theorem lintegral_product_cons (extent : Nat) (rest : Shape)
    (family : Shape.Index (extent :: rest) → GradedKernel source target .prob) (input : carrier)
    {integrand : (Shape.Index (extent :: rest) → result) → ENNReal}
    (integrandMeasurable :
      ENNRealMeasurable (Space.pi fun _ : Shape.Index (extent :: rest) => target) integrand) :
    lintegral ((product (extent :: rest) family).kernel input) integrand =
      lintegral ((finProduct extent fun coordinate =>
          product rest fun index => family (coordinate, index)).kernel input)
        (fun table => integrand fun index => table index.1 index.2) :=
  lintegral_map _ _ (Space.pi_measurable fun index : Fin extent × Shape.Index rest =>
    MeasurableMap.comp
      (Space.coordinate_measurable (fun _ : Shape.Index rest => target) index.2)
      (Space.coordinate_measurable
        (fun _ : Fin extent => Space.pi fun _ : Shape.Index rest => target) index.1))
    integrandMeasurable

/-- Reading one entry of the shaped product `vmap` denotes reads that entry's
factor. -/
@[trust_claim] theorem lintegral_product_coordinate :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target .prob) →
    (index : Shape.Index shape) → (input : carrier) → (function : result → ENNReal) →
    ENNRealMeasurable target function →
    lintegral ((product shape family).kernel input) (fun table => function (table index)) =
      lintegral ((family index).kernel input) function
  | [], family, index, input, function, functionMeasurable => by
    have coordinateMeasurable : ENNRealMeasurable (Space.pi fun _ : Shape.Index [] => target)
        (fun table => function (table index)) :=
      ENNRealMeasurable.comp functionMeasurable
        (Space.coordinate_measurable (fun _ : Shape.Index [] => target) index)
    change lintegral (Kernel.map (family ()).kernel _ _ input) _ = _
    rw [Kernel.map_apply, lintegral_map _ _ _ coordinateMeasurable]
    rfl
  | extent :: rest, family, (outer, inner), input, function, functionMeasurable =>
    (lintegral_product_cons extent rest family input (ENNRealMeasurable.comp functionMeasurable
      (Space.coordinate_measurable (fun _ : Shape.Index (extent :: rest) => target)
        (outer, inner)))).trans <|
    (lintegral_finProduct_coordinate extent _ outer input
      (fun table : Shape.Index rest → result => function (table inner))
      (ENNRealMeasurable.comp functionMeasurable
        (Space.coordinate_measurable (fun _ : Shape.Index rest => target) inner))).trans
      (lintegral_product_coordinate rest _ inner input function functionMeasurable)

/-- Reading two distinct entries of the shaped product `vmap` denotes reads
their two factors independently. -/
@[trust_claim] theorem lintegral_product_pair :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target .prob) →
    (first second : Shape.Index shape) → first ≠ second → (input : carrier) →
    (function : result × result → ENNReal) →
    ENNRealMeasurable (Space.product target target) function →
    lintegral ((product shape family).kernel input)
        (fun table => function (table first, table second)) =
      lintegral ((family first).kernel input) (fun value =>
        lintegral ((family second).kernel input) (fun other => function (value, other)))
  | [], _, (), (), distinct, _, _, _ => absurd rfl distinct
  | extent :: rest, family, (outer, inner), (otherOuter, otherInner), distinct, input,
      function, functionMeasurable => by
    have pairMeasurable : ENNRealMeasurable
        (Space.pi fun _ : Shape.Index (extent :: rest) => target)
        (fun table => function (table (outer, inner), table (otherOuter, otherInner))) :=
      ENNRealMeasurable.comp functionMeasurable (Space.pair_measurable
        (Space.coordinate_measurable (fun _ : Shape.Index (extent :: rest) => target)
          (outer, inner))
        (Space.coordinate_measurable (fun _ : Shape.Index (extent :: rest) => target)
          (otherOuter, otherInner)))
    refine (lintegral_product_cons extent rest family input pairMeasurable).trans ?_
    by_cases same : outer = otherOuter
    · subst same
      have innerDistinct : inner ≠ otherInner := fun equal => distinct (equal ▸ rfl)
      exact (lintegral_finProduct_coordinate extent _ outer input
        (fun table : Shape.Index rest → result => function (table inner, table otherInner))
        (ENNRealMeasurable.comp functionMeasurable (Space.pair_measurable
          (Space.coordinate_measurable (fun _ : Shape.Index rest => target) inner)
          (Space.coordinate_measurable (fun _ : Shape.Index rest => target) otherInner)))).trans
        (lintegral_product_pair rest _ inner otherInner innerDistinct input function
          functionMeasurable)
    · have readMeasurable : ENNRealMeasurable
          (Space.product (Space.pi fun _ : Shape.Index rest => target)
            (Space.pi fun _ : Shape.Index rest => target))
          (fun tables => function (tables.1 inner, tables.2 otherInner)) :=
        ENNRealMeasurable.comp functionMeasurable (Space.pair_measurable
          (MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Shape.Index rest => target) inner)
            (Space.first_measurable _ _))
          (MeasurableMap.comp
            (Space.coordinate_measurable (fun _ : Shape.Index rest => target) otherInner)
            (Space.second_measurable _ _)))
      refine (lintegral_finProduct_pair extent _ outer otherOuter same input
        (fun tables : (Shape.Index rest → result) × (Shape.Index rest → result) =>
          function (tables.1 inner, tables.2 otherInner)) readMeasurable).trans ?_
      refine (lintegral_congr _ fun table : Shape.Index rest → result =>
          lintegral_product_coordinate rest (fun index => family (otherOuter, index)) otherInner
            input (fun other => function (table inner, other))
            (section_measurable functionMeasurable (table inner))).trans ?_
      exact lintegral_product_coordinate rest (fun index => family (outer, index)) inner input
        (fun value => lintegral ((family (otherOuter, otherInner)).kernel input)
          (fun other => function (value, other)))
        (lintegral_section_measurable _ ((family (otherOuter, otherInner)).sfinite.measure input)
          functionMeasurable)

/-- A finite product whose factors are Diracs at one input is the Dirac at the
tuple of their points. -/
@[trust_claim] theorem finProduct_dirac {grade : Grade} :
    (extent : Nat) → (family : Fin extent → GradedKernel source target grade) →
    {input : carrier} → {points : Fin extent → result} →
    (∀ coordinate,
      (family coordinate).kernel input = Measure.dirac target (points coordinate)) →
    (finProduct extent family).kernel input =
      Measure.dirac (Space.pi fun _ : Fin extent => target) points
  | 0, _, _, _, _ => by
    change Measure.dirac _ (fun coordinate : Fin 0 => coordinate.elim0) = _
    exact congrArg _ (funext fun coordinate => coordinate.elim0)
  | extent + 1, family, input, points, factors => by
    change (Kernel.map ((family 0).pair _).kernel _ _) input = _
    rw [Kernel.map_apply, pair_apply, Kernel.prod_eq_dirac (factors 0)
      (finProduct_dirac extent _ (points := fun coordinate => points coordinate.succ)
        fun coordinate => factors coordinate.succ), Measure.map_dirac]
    exact congrArg _ (funext fun coordinate => by cases coordinate using Fin.cases <;> rfl)

/-- A shaped product whose factors are Diracs at one input is the Dirac at the
table of their points. -/
@[trust_claim] theorem product_dirac {grade : Grade} :
    (shape : Shape) → (family : Shape.Index shape → GradedKernel source target grade) →
    {input : carrier} → {points : Shape.Index shape → result} →
    (∀ index, (family index).kernel input = Measure.dirac target (points index)) →
    (product shape family).kernel input =
      Measure.dirac (Space.pi fun _ : Shape.Index shape => target) points
  | [], family, input, points, factors => by
    change (Kernel.map (family ()).kernel _ _) input = _
    rw [Kernel.map_apply, factors (), Measure.map_dirac]
    rfl
  | extent :: rest, family, input, points, factors => by
    change (Kernel.map (finProduct _ _).kernel _ _) input = _
    rw [Kernel.map_apply,
      finProduct_dirac extent _ (points := fun coordinate index => points (coordinate, index))
        fun coordinate => product_dirac rest _ fun index => factors (coordinate, index),
      Measure.map_dirac]
    rfl

end GradedKernel

namespace Meaning

variable {context : Ctx} {shape : Shape} {argument ty : Ty}
  {environment : FirstOrderContext context}

/-- One entry of a probability `vmap` has the law of the body at that entry's
argument. -/
@[trust_claim] theorem lintegral_vmap_coordinate (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (index : Shape.Index shape) (input : Env base context)
    (function : ty.denote base → ENNReal)
    (functionMeasurable : ENNRealMeasurable result.space function) :
    lintegral ((vmap argumentType values measurable body).kernel input)
        (fun table => function (table index)) =
      lintegral (body.kernel (values.eval base pure input index, input)) function :=
  GradedKernel.lintegral_product_coordinate shape _ index input function functionMeasurable

/-- Two distinct entries of a probability `vmap` are independent, each with the
law of the body at its own argument. -/
@[trust_claim] theorem lintegral_vmap_pair (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape)
    {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result .prob)
    (first second : Shape.Index shape) (distinct : first ≠ second) (input : Env base context)
    (function : ty.denote base × ty.denote base → ENNReal)
    (functionMeasurable : ENNRealMeasurable (Space.product result.space result.space) function) :
    lintegral ((vmap argumentType values measurable body).kernel input)
        (fun table => function (table first, table second)) =
      lintegral (body.kernel (values.eval base pure input first, input)) (fun value =>
        lintegral (body.kernel (values.eval base pure input second, input))
          (fun other => function (value, other))) :=
  GradedKernel.lintegral_product_pair shape _ first second distinct input function
    functionMeasurable


/-- A `vmap` whose body is a Dirac at every entry's argument is the Dirac at the
table of those points. -/
@[trust_claim] theorem vmap_dirac {grade : Grade} (argumentType : FirstOrder argument)
    {result : FirstOrder ty} (values : context ⊢ argument^shape) {pure : Pure values}
    (measurable : ValueMeasurable environment (.tensor shape argumentType) values pure)
    (body : Meaning (FirstOrderContext.cons argumentType environment) result grade)
    (input : Env base context) (points : Shape.Index shape → ty.denote base)
    (entries : ∀ index, body.kernel (values.eval base pure input index, input) =
      Measure.dirac result.space (points index)) :
    (vmap argumentType values measurable body).kernel input =
      Measure.dirac (FirstOrder.tensor shape result).space points :=
  GradedKernel.product_dirac shape _ entries

end Meaning

end RePPL.Ch.Semantics
