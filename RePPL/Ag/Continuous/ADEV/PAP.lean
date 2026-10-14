import RePPL.Ag.Continuous.ADEV.Rules
import RePPL.Ch.Semantics.PAP.Phrase
import Problib.Analysis.PAP.Lebesgue
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! ADEV's pathwise tangent is the intensional derivative almost everywhere.

A first-order deterministic numeric value is PAP on its context's reals, and any
representation of it has an intensional derivative. Along the coordinate line
through a point, the environment is a related curve, and its dual carries the
coordinate's unit tangent. The value lemma then relates the value's curve to
its dual, so the dual's tangent is the derivative along the line wherever the
value is `Admissible` at the point. Lebesgue-almost everywhere that derivative
is the representation's intensional derivative, by `intensionalDerivative_ae`
and the uniqueness of derivatives.

The value's sites are admissible on a ball around almost every point. A real
comparison is a Boolean reading, PAP by the fragment's theorem, so its two
fibres are c-analytic. Almost every point of each fibre has a ball inside it,
and there the comparison is constant, so it is `Steady`: a related curve's
reals are continuous at zero, and the curve stays in the ball. A division and
a clamp read the same way the two comparisons of their operand with zero. Where
both are false the operand is zero on a ball, and else it is nonzero.

A return's generated program draws its value's dual, and a library call's draws
the call's value with the chain rule's tangent. At a coordinate dual either is
surely the program's value and its intensional derivative. A call needs its
slope to be its derivative, which `PartialSmooth` names: a positive argument for
log and square root. That is not almost everywhere, because on a negative
argument the call is the zero extension and its slope is not zero. A bind is
not covered. Its rule asks the continuation along every related curve of the
extended context, and a continuation that compares the bound value with the
constant that the source returns is not admissible anywhere.
-/

set_option autoImplicit false

open Problib.Measure
open Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Real
open Problib.Analysis.Real.FiniteVector (carrier ball addVector zeroVector ball_mono ball_center pairVector)
open Problib.Analysis.Real.PowerSeries
open Problib.Analysis.PAP
open Problib.Measure.Real (volumePi)
open RePPL.Ch RePPL.Ch.Semantics

namespace RePPL.Ag.Continuous.ADEV

/-! ### Coordinates of environments -/

/-- A value's dual with a tangent: a real carrier pairs its real with the
tangent, and a unit-interval value stays as it is, which the transform holds
fixed. -/
def scalarDual : {ty : Ty} → Scalar ty → ty.denote base → selection.Carrier →
    (dualTy ty).denote base
  | _, .real, value, tangent => (value, tangent)
  | _, .nnreal, value, tangent => (NNReal.toReal value, tangent)
  | _, .positive, value, tangent => (value, tangent)
  | _, .unitInterval, value, _ => value

/-- A tangent the transform can carry: any tangent of a real carrier, and only
zero on the unit interval. -/
def ScalarFixed : {ty : Ty} → Scalar ty → selection.Carrier → Prop
  | _, .real, _ => True
  | _, .nnreal, _ => True
  | _, .positive, _ => True
  | _, .unitInterval, tangent => tangent = zero

/-- A related curve's real stays within any radius of its start near zero. -/
theorem scalar_near_start {ty : Ty} (scalar : Scalar ty)
    {curve : selection.Carrier → ty.denote base} {dual : (dualTy ty).denote base}
    (related : Related .two ty curve dual) {radius : selection.Carrier}
    (positive : lt zero radius) :
    NearZero fun step =>
      lt (abs (sub (scalar.toReal (curve step)) (scalar.toReal (curve zero)))) radius := by
  have ofSlope {function : selection.Carrier → selection.Carrier} {slope : selection.Carrier}
      (differentiable : HasDerivative function zero slope) :
      NearZero fun step => lt (abs (sub (function step) (function zero))) radius := by
    obtain ⟨width, widthPositive, close⟩ :=
      hasDerivative_continuous differentiable radius positive
    refine ⟨width, widthPositive, fun step small => ?_⟩
    show lt (abs (sub (function step) (function zero))) radius
    by_cases atZero : step = zero
    · rw [atZero, sub_self, abs_zero]
      exact positive
    · have near : lt (abs (sub (function (add zero step)) (function zero))) radius :=
        close step atZero small
      rwa [add_comm zero step, add_zero] at near
  cases scalar with
  | real => exact ofSlope related.2
  | nnreal => exact ofSlope related.2
  | positive => exact ofSlope related.2
  | unitInterval =>
      refine NearZero.mono related.1 fun step (equal : curve step = curve zero) => ?_
      show lt (abs (sub (curve step).val (curve zero).val)) radius
      rw [equal, sub_self, abs_zero]
      exact positive

/-- A curve whose real runs along a line near zero is related to the dual with
the line's slope, when the slope is one the carrier can carry. -/
theorem scalar_line_related {ty : Ty} (scalar : Scalar ty)
    {curve : selection.Carrier → ty.denote base} {start slope : selection.Carrier}
    (fixed : ScalarFixed scalar slope)
    (near : NearZero fun step => scalar.toReal (curve step) = line start slope step) :
    Related .two ty curve (scalarDual scalar (curve zero) slope) := by
  have moves : HasDerivative (fun step => scalar.toReal (curve step)) zero slope :=
    (line_slope start slope).congr_near_zero (near.mono fun _ equal => equal.symm)
  cases scalar with
  | real => exact ⟨rfl, moves⟩
  | nnreal => exact ⟨rfl, moves⟩
  | positive => exact ⟨rfl, moves⟩
  | unitInterval =>
      have still (step : selection.Carrier) : line start slope step = start := by
        show add start (mul slope step) = start
        rw [show slope = zero from fixed, zero_mul, add_zero]
      refine ⟨near.mono fun step equal => Subtype.ext ?_, rfl⟩
      exact (equal.trans (still step)).trans (near.at_zero.trans (still zero)).symm

end RePPL.Ag.Continuous.ADEV

namespace RePPL.Ch.Semantics.ScalarContext

open RePPL.Ag.Continuous.ADEV

/-- The reals an environment stands for, the inverse of `environment`. -/
def point : {context : Ctx} → ScalarContext context → Env base context →
    carrier context.length
  | [], _, _ => fun index => index.elim0
  | _ :: _, scalars, environment =>
      pairVector (point scalars.2 environment.2) fun _ => scalars.1.toReal environment.1

private theorem pairVector_castAdd {dimension : Nat} (point : carrier dimension)
    (value : carrier 1) (index : Fin dimension) :
    pairVector point value (Fin.castAdd 1 index) = point index :=
  congrFun (front_pairVector point value) index

theorem point_domain : {context : Ctx} → (scalars : ScalarContext context) →
    (environment : Env base context) → scalars.domain (scalars.point environment)
  | [], _, _ => True.intro
  | _ :: _, scalars, environment => by
      refine ⟨?_, ?_⟩
      · show scalars.2.domain (front (pairVector _ _))
        rw [front_pairVector]
        exact point_domain scalars.2 environment.2
      · show scalars.1.domain (pairVector _ _ (Fin.last _))
        rw [pairVector_last]
        exact Scalar.toReal_domain scalars.1 environment.1

@[trust_claim] theorem environment_point : {context : Ctx} → (scalars : ScalarContext context) →
    (environment : Env base context) →
      scalars.environment (scalars.point environment) (scalars.point_domain environment) =
        environment
  | [], _, _ => rfl
  | _ :: _, scalars, environment =>
      (environment_extend scalars.1 scalars.2 (scalars.2.point_domain environment.2) rfl _).trans
        (congrArg (Prod.mk environment.1) (environment_point scalars.2 environment.2))

@[trust_claim] theorem point_environment : {context : Ctx} → (scalars : ScalarContext context) →
    (point : carrier context.length) → (member : scalars.domain point) →
      scalars.point (scalars.environment point member) = point
  | [], _, _, _ => funext fun index => index.elim0
  | _ :: rest, scalars, point, member => by
      funext index
      induction index using Fin.addCases with
      | left index =>
          exact (pairVector_castAdd _ _ index).trans
            (congrFun (point_environment scalars.2 (front point) member.1) index)
      | right index =>
          have last : Fin.natAdd rest.length index = Fin.last rest.length := by
            rw [fin_one_eq_zero index]
            rfl
          show pairVector _ _ _ = _
          rw [last, pairVector_last]
          exact Scalar.toReal_ofReal scalars.1 _ member.2

/-- A related curve's reals stay in every ball around their start near zero. -/
@[trust_claim] theorem near_start : {context : Ctx} → (scalars : ScalarContext context) →
    {curve : selection.Carrier → Env base context} → {dual : Env base (dualCtx context)} →
    EnvRelated .two context curve dual → {radius : selection.Carrier} → lt zero radius →
      NearZero fun step => ball (scalars.point (curve zero)) radius (scalars.point (curve step))
  | [], _, _, _, _, _, _ => NearZero.of_forall fun _ index => index.elim0
  | _ :: rest, scalars, _, _, related, _, positive => by
      refine ((scalar_near_start scalars.1 related.1 positive).and
        (near_start scalars.2 related.2 positive)).mono fun step close index => ?_
      induction index using Fin.addCases with
      | left index =>
          show lt (abs (sub (pairVector _ _ (Fin.castAdd 1 index))
            (pairVector _ _ (Fin.castAdd 1 index)))) _
          rw [pairVector_castAdd, pairVector_castAdd]
          exact close.2 index
      | right index =>
          have last : Fin.natAdd rest.length index = Fin.last rest.length := by
            rw [fin_one_eq_zero index]
            rfl
          show lt (abs (sub (pairVector _ _ _) (pairVector _ _ _))) _
          rw [last, pairVector_last, pairVector_last]
          exact close.1

/-- The dual of an environment with one tangent per coordinate. -/
def dual : {context : Ctx} → ScalarContext context → Env base context →
    carrier context.length → Env base (dualCtx context)
  | [], _, _, _ => ()
  | _ :: _, scalars, environment, direction =>
      (scalarDual scalars.1 environment.1 (direction (Fin.last _)),
        dual scalars.2 environment.2 (front direction))

/-- A direction the transform can carry at every coordinate. -/
def Fixed : {context : Ctx} → ScalarContext context → carrier context.length → Prop
  | [], _, _ => True
  | _ :: _, scalars, direction =>
      ScalarFixed scalars.1 (direction (Fin.last _)) ∧ Fixed scalars.2 (front direction)

/-- The line through a vector in a direction. -/
noncomputable def lineVector {dimension : Nat} (point direction : carrier dimension)
    (step : selection.Carrier) : carrier dimension :=
  fun index => line (point index) (direction index) step

/-- A curve of environments that runs along a line of the domain near zero is
related to the dual with the line's direction. -/
@[trust_claim] theorem line_related : {context : Ctx} → (scalars : ScalarContext context) →
    (point direction : carrier context.length) → scalars.Fixed direction →
    {curve : selection.Carrier → Env base context} →
    NearZero (fun step => ∃ inside : scalars.domain (lineVector point direction step),
      curve step = scalars.environment _ inside) →
      EnvRelated .two context curve (scalars.dual (curve zero) direction)
  | [], _, _, _, _, _, _ => True.intro
  | _ :: _, scalars, point, direction, fixed, curve, near =>
      ⟨scalar_line_related scalars.1 fixed.1
          (near.mono fun _ ⟨inside, equal⟩ =>
            (congrArg (fun environment => scalars.1.toReal environment.1) equal).trans
              (Scalar.toReal_ofReal scalars.1 _ inside.2)),
        line_related scalars.2 (front point) (front direction) fixed.2
          (curve := fun step => (curve step).2)
          (near.mono fun _ ⟨inside, equal⟩ => ⟨inside.1, congrArg Prod.snd equal⟩)⟩

/-- Every environment of a ball around a point of the domain satisfies a
property. -/
def OnBall {context : Ctx} (scalars : ScalarContext context)
    (property : Env base context → Prop) (point : carrier context.length) : Prop :=
  ∃ radius, lt zero radius ∧ ∀ other (inside : scalars.domain other),
    ball point radius other → property (scalars.environment other inside)

theorem OnBall.and {context : Ctx} {scalars : ScalarContext context}
    {first second : Env base context → Prop} {point : carrier context.length}
    (left : scalars.OnBall first point) (right : scalars.OnBall second point) :
    scalars.OnBall (fun environment => first environment ∧ second environment) point := by
  obtain ⟨leftRadius, leftPositive, leftHolds⟩ := left
  obtain ⟨rightRadius, rightPositive, rightHolds⟩ := right
  rcases le_total leftRadius rightRadius with smaller | larger
  · exact ⟨leftRadius, leftPositive, fun other inside near =>
      ⟨leftHolds other inside near, rightHolds other inside (ball_mono smaller near)⟩⟩
  · exact ⟨rightRadius, rightPositive, fun other inside near =>
      ⟨leftHolds other inside (ball_mono larger near), rightHolds other inside near⟩⟩

theorem OnBall.mono {context : Ctx} {scalars : ScalarContext context}
    {first second : Env base context → Prop} {point : carrier context.length}
    (holds : scalars.OnBall first point) (entails : ∀ environment, first environment →
      second environment) : scalars.OnBall second point :=
  let ⟨radius, positive, inside⟩ := holds
  ⟨radius, positive, fun other member near => entails _ (inside other member near)⟩

/-- A reading that is constant on a ball around a point of the domain is steady
at the point. -/
@[trust_claim] theorem steady {context : Ctx} {α : Type} (scalars : ScalarContext context)
    {reading : Env base context → α} {point : carrier context.length}
    (member : scalars.domain point) {radius : selection.Carrier} (positive : lt zero radius)
    (constant : ∀ other (inside : scalars.domain other), ball point radius other →
      reading (scalars.environment other inside) = reading (scalars.environment point member)) :
    Steady .two reading (scalars.environment point member) := by
  intro curve dual related start
  refine (scalars.near_start related positive).mono fun step near => ?_
  rw [start, point_environment] at near
  show reading (curve step) = reading (curve zero)
  rw [← environment_point scalars (curve step), constant _ _ near, start]

/-- A reading constant on a ball is steady at every point of the ball. -/
theorem steady_within {context : Ctx} {α : Type} (scalars : ScalarContext context)
    {reading : Env base context → α} {value : α} {point : carrier context.length}
    {radius : selection.Carrier}
    (constant : ∀ other (inside : scalars.domain other), ball point radius other →
      reading (scalars.environment other inside) = value)
    {other : carrier context.length} (inside : scalars.domain other)
    (near : ball point radius other) : Steady .two reading (scalars.environment other inside) := by
  obtain ⟨width, positive, within⟩ := ball_open point radius other near
  exact scalars.steady inside positive fun nearby nearbyInside close =>
    (constant nearby nearbyInside (within nearby close)).trans
      (constant other inside near).symm

end RePPL.Ch.Semantics.ScalarContext

namespace RePPL.Ag.Continuous.ADEV

/-! ### Sites almost everywhere -/

/-- Almost every point of the domain has a ball on which a Boolean PAP reading
is constant: each fibre is c-analytic, so almost every point of it has a ball
inside it. -/
@[trust_claim] theorem bool_steady_ae {dimension : Nat} {domain : Set (carrier dimension)}
    (domainAnalytic : AnalyticSet domain)
    {reading : (point : carrier dimension) → domain point → Bool}
    (pap : Output.bool.PAP domain reading) :
    (volumePi dimension).AE fun point => ∀ member : domain point, ∃ radius, lt zero radius ∧
      ∀ other (inside : domain other), ball point radius other →
        reading other inside = reading point member := by
  obtain ⟨trueAnalytic, falseAnalytic⟩ := pap
  obtain ⟨identity⟩ := identity_representation domainAnalytic
  have fibre (value : Bool)
      (analytic : CAnalytic fun point => ∃ member, reading point member = value) :=
    (identity.restrict analytic).intensionalDerivative_ae (volumePi_null_analytic_zeros dimension)
  refine ((fibre true trueAnalytic).and (fibre false falseAnalytic)).mono
    fun point holds member => ?_
  cases reads : reading point member with
  | true =>
      obtain ⟨radius, positive, inside⟩ := (holds.1 ⟨member, member, reads⟩).1
      exact ⟨radius, positive, fun other _ near =>
        let ⟨_, otherReads⟩ := (inside other near).2
        otherReads⟩
  | false =>
      obtain ⟨radius, positive, inside⟩ := (holds.2 ⟨member, member, reads⟩).1
      exact ⟨radius, positive, fun other _ near =>
        let ⟨_, otherReads⟩ := (inside other near).2
        otherReads⟩

variable {context : Ctx}

/-- A fragment test is constant on a ball around almost every point. -/
theorem test_ae (scalars : ScalarContext context) (test : context ⊢ 𝔹)
    (fragment : test.NumericFragment) (pure : Pure test) :
    (volumePi context.length).AE fun point => ∀ member : scalars.domain point,
      scalars.OnBall (fun environment => test.eval base pure environment =
        test.eval base pure (scalars.environment point member)) point :=
  bool_steady_ae scalars.domain_analytic (Phrase.value_pap scalars test fragment pure .bool)

private theorem not_lt_of_realLt {left right : selection.Carrier}
    (fails : base.realLt left right = false) : ¬lt left right :=
  fun less => Bool.false_ne_true (fails.symm.trans (realLt_true less))

private theorem zero_of_realLt {value : selection.Carrier}
    (below : base.realLt value (selection.ofRat 0) = false)
    (above : base.realLt (selection.ofRat 0) value = false) : value = zero := by
  rw [ofRat_zero] at below above
  refine Classical.byContradiction fun nonzero => ?_
  rcases lt_or_lt_of_ne nonzero with less | more
  · exact not_lt_of_realLt below less
  · exact not_lt_of_realLt above more

private theorem realLt_zero_false (value : selection.Carrier) (vanishes : value = zero) :
    base.realLt value (selection.ofRat 0) = false ∧
      base.realLt (selection.ofRat 0) value = false := by
  rw [vanishes, ofRat_zero]
  exact ⟨realLt_false (lt_irrefl zero), realLt_false (lt_irrefl zero)⟩

/-- A real operand is nonzero or steady on a ball around almost every point.
Its two comparisons with zero are constant on the ball, and where both fail at
one point they fail at every point, so the operand is zero on the ball. -/
@[trust_claim] theorem vanishing_ae (scalars : ScalarContext context) (operand : context ⊢ ℝ)
    (fragment : operand.NumericFragment) (pure : Pure operand) :
    (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (fun environment => operand.eval base pure environment ≠ zero ∨
        Steady .two (operand.eval base pure) environment) point := by
  let below : context ⊢ 𝔹 := .binary .realLt operand (.real 0)
  let above : context ⊢ 𝔹 := .binary .realLt (.real 0) operand
  refine ((test_ae scalars below ⟨fragment, True.intro⟩
      (Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩)).and
    (test_ae scalars above ⟨True.intro, fragment⟩
      (Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩))).mono
    fun point holds member => ?_
  obtain ⟨radius, positive, both⟩ := (holds.1 member).and (holds.2 member)
  refine ⟨radius, positive, fun other inside near => ?_⟩
  by_cases vanishes : operand.eval base pure (scalars.environment other inside) = zero
  · refine .inr (scalars.steady_within (value := zero) (fun nearby nearbyInside close => ?_)
      inside near)
    have tests := realLt_zero_false _ vanishes
    exact zero_of_realLt ((both nearby nearbyInside close).1.trans
        ((both other inside near).1.symm.trans tests.1))
      ((both nearby nearbyInside close).2.trans ((both other inside near).2.symm.trans tests.2))
  · exact .inl vanishes

/-- What the site theorem states at each judgment. A fragment value is
admissible on a ball around almost every point of the domain. -/
def AdmissibleMotive : {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase => ∀ (scalars : ScalarContext context) (pure : Pure phrase),
      (volumePi context.length).AE fun point => scalars.domain point →
        scalars.OnBall (Admissible .two phrase pure) point
  | .code _ _, _ => True
  | .args _, _ => True

private theorem trivially {ty : Ty} (value : context ⊢ ty) (pure : Pure value)
    (scalars : ScalarContext context)
    (always : ∀ environment, Admissible .two value pure environment) :
    (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (Admissible .two value pure) point :=
  Measure.ae_of_forall fun _ _ => ⟨one, one_positive, fun _ _ _ => always _⟩

/-- The site theorem at a unary row, from its operand's. The clamp adds its
vanishing fact, which fails only on a null set. -/
theorem UnaryOp.admissible_ae {argument result : Ty} (op : UnaryOp argument result)
    (operand : context ⊢ argument) (fragment : (Phrase.unary op operand).NumericFragment)
    (scalars : ScalarContext context) (pure : Pure (Phrase.unary op operand))
    (child : (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (ADEV.Admissible .two operand pure) point) :
    (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (ADEV.Admissible .two (Phrase.unary op operand) pure) point := by
  cases op with
  | toNNReal =>
      exact (child.and (vanishing_ae scalars operand fragment.operand pure)).mono
        fun _ holds member => (holds.1 member).and (holds.2 member)
  | natToReal => exact False.elim fragment
  | natFloor => exact False.elim fragment
  | intervalToReal => exact child
  | nnrealToReal => exact child
  | positiveToReal => exact child
  | positiveToNNReal => exact child
  | intervalToNNReal => exact child
  | realNeg => exact child
  | positiveSqrt => exact child
  | expPositive => exact child
  | logPositive => exact child
  | sin | cos | atan | logNormalCdf => exact child
  | log1p =>
      exact (child.and (vanishing_ae scalars (.binary .realAdd (.real 1) operand)
          ⟨True.intro, fragment.operand⟩ (Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩))).mono
        fun _ holds member => (holds.1 member).and (holds.2 member)
  | lgamma | toPositive | normalCdf => exact False.elim fragment

/-- The site theorem at a binary row, from its operands'. A division adds its
vanishing fact and a real comparison its test's, each failing only on a null
set. -/
theorem BinaryOp.admissible_ae {leftType rightType result : Ty}
    (op : BinaryOp leftType rightType result) (left : context ⊢ leftType)
    (right : context ⊢ rightType) (fragment : (Phrase.binary op left right).NumericFragment)
    (scalars : ScalarContext context) (pure : Pure (Phrase.binary op left right))
    (leftAdmissible : (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (ADEV.Admissible .two left (Pure.left pure)) point)
    (rightAdmissible : (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (ADEV.Admissible .two right (Pure.right pure)) point) :
    (volumePi context.length).AE fun point => scalars.domain point →
      scalars.OnBall (ADEV.Admissible .two (Phrase.binary op left right) pure) point := by
  have both := leftAdmissible.and rightAdmissible
  have plain := both.mono fun _ holds member => (holds.1 member).and (holds.2 member)
  cases op with
  | realDiv =>
      exact (both.and (vanishing_ae scalars right fragment.binary_parts.2 (Pure.right pure))).mono
        fun _ holds member => (holds.1.1 member).and ((holds.1.2 member).and (holds.2 member))
  | realLt =>
      refine (plain.and (test_ae scalars (.binary .realLt left right) fragment pure)).mono
        fun point holds member => ?_
      obtain ⟨radius, positive, inside⟩ := (holds.1 member).and (holds.2 member)
      exact ⟨radius, positive, fun other otherInside near =>
        ⟨(inside other otherInside near).1.1, (inside other otherInside near).1.2,
          .inr (scalars.steady_within (fun nearby nearbyInside close =>
            (inside nearby nearbyInside close).2) otherInside near)⟩⟩
  | intervalLt => exact plain
  | realAdd => exact plain
  | realMul => exact plain
  | realSub => exact plain
  | nnrealAdd => exact plain
  | nnrealMul => exact plain
  | positiveAdd => exact plain
  | positiveAddNNReal => exact plain
  | positiveMul => exact plain
  | positiveDiv => exact plain
  | realDivPositive => exact plain
  | natEq | natAdd | natSub | natLt => exact fragment.elim

@[trust_claim] theorem admissible_ae {judgment : Judgment} (phrase : Phrase context judgment) :
    phrase.NumericFragment → AdmissibleMotive phrase := by
  induction phrase with
  | var => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | bool => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | real => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | nnrat => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | positive => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | interval => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | nullary => exact fun _ scalars pure => trivially _ pure scalars fun _ => True.intro
  | unary op operand operandAdmissible =>
      intro fragment scalars pure
      exact UnaryOp.admissible_ae op operand fragment scalars pure
        (operandAdmissible fragment.operand scalars pure)
  | binary op left right leftAdmissible rightAdmissible =>
      intro fragment scalars pure
      exact BinaryOp.admissible_ae op left right fragment scalars pure
        (leftAdmissible fragment.binary_parts.1 scalars (Pure.left pure))
        (rightAdmissible fragment.binary_parts.2 scalars (Pure.right pure))
  | ite condition left right conditionAdmissible leftAdmissible rightAdmissible =>
      intro fragment scalars pure
      refine (((conditionAdmissible fragment.1 scalars (Pure.left pure)).and
          (leftAdmissible fragment.2.1 scalars (Pure.left (Pure.right pure)))).and
          (rightAdmissible fragment.2.2 scalars (Pure.right (Pure.right pure)))).mono
        fun _ holds member => ?_
      exact ((holds.1.1 member).and ((holds.1.2 member).and (holds.2 member))).mono
        fun _ admits => ⟨admits.1, fun _ => admits.2.1, fun _ => admits.2.2⟩
  | _ =>
      intro fragment
      first
        | exact True.intro
        | exact False.elim fragment

/-! ### Tangents along coordinates -/

/-- The unit direction of one coordinate. -/
noncomputable def axis {dimension : Nat} (input : Fin dimension) : carrier dimension :=
  replaceCoordinate (zeroVector dimension) input one

private theorem slice_line {dimension : Nat} (point : carrier dimension) (input : Fin dimension)
    (step : selection.Carrier) :
    addVector point (replaceCoordinate (zeroVector dimension) input step) =
      ScalarContext.lineVector point (axis input) step := by
  funext index
  show add (point index) (replaceCoordinate (zeroVector dimension) input step index) =
    add (point index) (mul (replaceCoordinate (zeroVector dimension) input one index) step)
  unfold replaceCoordinate
  by_cases same : index = input
  · rw [ite_eq_left same, ite_eq_left same, one_mul]
  · rw [ite_eq_right same, ite_eq_right same]
    exact congrArg (add (point index)) (zero_mul step).symm

private theorem line_ball {dimension : Nat} (point : carrier dimension) (input : Fin dimension)
    {radius step : selection.Carrier} (positive : lt zero radius) (small : lt (abs step) radius) :
    ball point radius (ScalarContext.lineVector point (axis input) step) := by
  intro index
  show lt (abs (sub (add (point index) (mul (axis input index) step)) (point index))) radius
  rw [add_sub_self]
  unfold axis replaceCoordinate
  by_cases same : index = input
  · rw [ite_eq_left same, one_mul]
    exact small
  · rw [ite_eq_right same]
    show lt (abs (mul zero step)) radius
    rw [zero_mul, abs_zero]
    exact positive

/-- Along the coordinate line through almost every point of the domain, a
represented map has the representation's intensional derivative, and its
curve of environments is related to the coordinate's dual. -/
private theorem along_axis (scalars : ScalarContext context)
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    {point : carrier context.length} (member : scalars.domain point)
    (regular : (∃ radius, lt zero radius ∧
        ∀ other, ball point radius other → scalars.domain other) ∧
      ∀ input output, HasDerivative
        (coordinateSliceAt (fun other => function other output) point input)
        zero (representation.intensionalDerivative point input output))
    (input : Fin context.length) (fixed : scalars.Fixed (axis input)) :
    ∃ curve : selection.Carrier → Env base context,
      curve zero = scalars.environment point member ∧
      EnvRelated .two context curve (scalars.dual (scalars.environment point member) (axis input)) ∧
      NearZero (fun step => ∃ inside, curve step = scalars.environment
        (ScalarContext.lineVector point (axis input) step) inside) ∧
      HasDerivative (fun step => function (ScalarContext.lineVector point (axis input) step) 0)
        zero (representation.intensionalDerivative point input 0) := by
  classical
  obtain ⟨⟨radius, positive, inside⟩, slopes⟩ := regular
  let curve : selection.Carrier → Env base context := fun step =>
    if lies : scalars.domain (ScalarContext.lineVector point (axis input) step) then
      scalars.environment _ lies
    else scalars.environment point member
  have near : NearZero fun step => ∃ lies, curve step = scalars.environment
      (ScalarContext.lineVector point (axis input) step) lies :=
    ⟨radius, positive, fun step small =>
      let lies := inside _ (line_ball point input positive small)
      ⟨lies, dite_eq_left lies⟩⟩
  have start : curve zero = scalars.environment point member := by
    obtain ⟨lies, equal⟩ := near.at_zero
    rw [equal]
    refine ScalarContext.environment_congr scalars (funext fun index => ?_) lies member
    exact line_at_zero (point index) (axis input index)
  have related := scalars.line_related point (axis input) fixed near
  rw [start] at related
  refine ⟨curve, start, related, near, ?_⟩
  have slope := slopes input 0
  refine slope.congr_near_zero (NearZero.of_forall fun step => ?_)
  show function (addVector point (replaceCoordinate (zeroVector _) input step)) 0 =
    function (ScalarContext.lineVector point (axis input) step) 0
  rw [slice_line]

/-- Almost everywhere on the domain, a fragment value's dual at the coordinate
dual of a point is the value and the intensional derivative of any
representation of it, along every coordinate the transform can carry. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.value_tangent_ae (scalars : ScalarContext context)
    (value : context ⊢ ℝ) (fragment : value.NumericFragment) (pure : Pure value)
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    (agrees : ∀ point member,
      function point = linePoint (value.eval base pure (scalars.environment point member))) :
    (volumePi context.length).AE fun point => ∀ member : scalars.domain point,
      ∀ input, scalars.Fixed (axis input) →
        (dualValue value).eval base (dualValue_pure pure)
            (scalars.dual (scalars.environment point member) (axis input)) =
          (value.eval base pure (scalars.environment point member),
            representation.intensionalDerivative point input 0) := by
  refine ((representation.intensionalDerivative_ae (volumePi_null_analytic_zeros _)).and
    (admissible_ae value fragment scalars pure)).mono fun point holds member input fixed => ?_
  obtain ⟨curve, start, related, near, slope⟩ :=
    along_axis scalars representation member (holds.1 member) input fixed
  obtain ⟨_, admitsPositive, admits⟩ := holds.2 member
  have admissible : Admissible .two value pure (curve zero) := by
    rw [start]
    exact admits point member (ball_center point admitsPositive)
  have valueRelated := dualValue_related value pure related admissible
  have primal : value.eval base pure (curve zero) = _ := valueRelated.1
  rw [start] at primal
  refine Prod.ext primal.symm ((hasDerivativeOn_two_iff.mp valueRelated.2).unique ?_)
  refine slope.congr_near_zero (near.mono fun step ⟨lies, equal⟩ => ?_)
  show function _ 0 = value.eval base pure (curve step)
  rw [agrees _ lies, equal]
  rfl

/-! ### Code -/

/-- A return's generated program at the coordinate dual of almost every point
is surely the value and its intensional derivative, at the unit weight. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.ret_tangent_ae (scalars : ScalarContext context)
    (value : context ⊢ ℝ) (fragment : value.NumericFragment) (pure : Pure value)
    {environment : FirstOrderContext context}
    (evidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue value))
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    (agrees : ∀ point member,
      function point = linePoint (value.eval base pure (scalars.environment point member))) :
    (volumePi context.length).AE fun point => ∀ member : scalars.domain point,
      ∀ input, scalars.Fixed (axis input) →
        ⟦(Generated.ret (environment := environment) (result := .real) value
            evidence).interpretation⟧
            (scalars.dual (scalars.environment point member) (axis input)) =
          Measure.dirac (FirstOrder.space (.product jetFirstOrder jetFirstOrder))
            ((value.eval base pure (scalars.environment point member),
                representation.intensionalDerivative point input 0),
              (base.realLiteral 1, base.realLiteral 0)) :=
  (value.value_tangent_ae scalars fragment pure representation agrees).mono
    fun _ holds member input fixed =>
      (Generated.ret_kernel value evidence _).trans
        (congrArg (fun jet => Measure.dirac _ (jet, (base.realLiteral 1, base.realLiteral 0)))
          (holds member input fixed))

/-- A bind of a returned fragment value into a returned fragment body generates,
through `bindReturnFill`, the program of the body with the value substituted,
which stays in the fragment. At the coordinate dual of almost every point that
program is surely the substituted body's value and its intensional derivative,
at the unit weight. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.bind_tangent_ae (scalars : ScalarContext context) {first : Ty}
    (value : context ⊢ first) (body : (context, first) ⊢ ℝ)
    (valueFragment : value.NumericFragment) (bodyFragment : body.NumericFragment)
    (pure : Pure (body.subst (Substitution.single value)))
    {environment : FirstOrderContext context}
    (evidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue (body.subst (Substitution.single value))))
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    (agrees : ∀ point member, function point = linePoint
      ((body.subst (Substitution.single value)).eval base pure
        (scalars.environment point member))) :
    (volumePi context.length).AE fun point => ∀ member : scalars.domain point,
      ∀ input, scalars.Fixed (axis input) →
        ⟦(Generated.ret (environment := environment) (result := .real)
            (body.subst (Substitution.single value)) evidence).interpretation⟧
            (scalars.dual (scalars.environment point member) (axis input)) =
          Measure.dirac (FirstOrder.space (.product jetFirstOrder jetFirstOrder))
            (((body.subst (Substitution.single value)).eval base pure
                (scalars.environment point member),
                representation.intensionalDerivative point input 0),
              (base.realLiteral 1, base.realLiteral 0)) :=
  (body.subst (Substitution.single value)).ret_tangent_ae scalars
    (Phrase.NumericFragment.subst body bodyFragment (Substitution.single value) fun boundVar => by
      cases boundVar with
      | head => exact valueFragment
      | tail => trivial)
    pure evidence representation agrees

/-- Where a library call's slope is its derivative: at a positive argument for
log and square root, and everywhere for the exponential and π. -/
abbrev PartialSmooth (function : RealFunction) (argument : context ⊢ ℝ)
    (pure : Pure argument) (environment : Env base context) : Prop :=
  RealFunction.Smooth function (argument.eval base pure environment)

/-- A library call's generated program at the coordinate dual of almost every
point where the call is `PartialSmooth` is surely the call's value and its
intensional derivative, at the unit weight. -/
@[trust_claim] theorem _root_.RePPL.Ch.Phrase.realFn_tangent_ae (scalars : ScalarContext context)
    (function : RealFunction) (argument : context ⊢ ℝ)
    (fragment : argument.NumericFragment) (pure : Pure argument)
    {environment : FirstOrderContext context}
    (evidence : ValueEvidence (dual_firstOrderContext environment) jetFirstOrder
      (dualValue argument))
    {call : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain call)
    (agrees : ∀ point member, call point = linePoint
      (realFunction function (argument.eval base pure (scalars.environment point member)))) :
    (volumePi context.length).AE fun point => ∀ member : scalars.domain point,
      PartialSmooth function argument pure (scalars.environment point member) →
      ∀ input, scalars.Fixed (axis input) →
        ⟦(Generated.realFn (environment := environment) function argument
            evidence).interpretation⟧
            (scalars.dual (scalars.environment point member) (axis input)) =
          Measure.dirac (FirstOrder.space (.product jetFirstOrder jetFirstOrder))
            ((realFunction function (argument.eval base pure (scalars.environment point member)),
                representation.intensionalDerivative point input 0),
              (base.realLiteral 1, base.realLiteral 0)) := by
  obtain ⟨inner, ⟨innerRepresentation⟩, innerAgrees⟩ :=
    (Phrase.value_pap scalars argument fragment pure (.scalar .real)).representation
  refine (((representation.intensionalDerivative_ae (volumePi_null_analytic_zeros _)).and
      (innerRepresentation.intensionalDerivative_ae (volumePi_null_analytic_zeros _))).and
      (argument.value_tangent_ae scalars fragment pure innerRepresentation innerAgrees)).mono
    fun point holds member smooth input fixed => ?_
  obtain ⟨_, _, _, near, slope⟩ :=
    along_axis scalars representation member (holds.1.1 member) input fixed
  obtain ⟨_, _, _, _, innerSlope⟩ :=
    along_axis scalars innerRepresentation member (holds.1.2 member) input fixed
  let jet := (dualValue argument).eval base evidence.pure
    (scalars.dual (scalars.environment point member) (axis input))
  have jetEq : jet = (argument.eval base pure (scalars.environment point member),
      innerRepresentation.intensionalDerivative point input 0) :=
    holds.2 member input fixed
  have innerZero : inner (ScalarContext.lineVector point (axis input) zero) 0 =
      argument.eval base pure (scalars.environment point member) := by
    have lineZero : ScalarContext.lineVector point (axis input) zero = point :=
      funext fun index => line_at_zero (point index) (axis input index)
    rw [lineZero, innerAgrees point member]
    rfl
  have outer : HasDerivative (realFunction function)
      (inner (ScalarContext.lineVector point (axis input) zero) 0)
      (realFnSlope function (argument.eval base pure (scalars.environment point member))) := by
    rw [innerZero]
    exact real_fn_hasDerivative smooth
  have chain := hasDerivative_comp
    (inner := fun step => inner (ScalarContext.lineVector point (axis input) step) 0)
    (point := zero) outer innerSlope
  have callSlope : representation.intensionalDerivative point input 0 =
      mul (realFnSlope function (argument.eval base pure (scalars.environment point member)))
        (innerRepresentation.intensionalDerivative point input 0) := by
    refine slope.unique (chain.congr_near_zero (near.mono fun step ⟨lies, _⟩ => ?_))
    show realFunction function (inner _ 0) = call _ 0
    rw [agrees _ lies, innerAgrees _ lies]
    rfl
  simp only [Generated.realFn, Interpretation.kernel, Interpretation.bind, Interpretation.ret,
    Interpretation.realFn]
  rw [Meaning.ret_bind_apply, bind_return_apply, realFn_kernel_apply, Measure.map_dirac]
  show Measure.dirac _ ((realFunction function jet.1,
      (Generated.realFnTangent function).eval base
        (Generated.realFnTangentEvidence (dual_firstOrderContext environment) function).pure
        (realFunction function jet.1, jet, _)),
      (base.realLiteral 1, base.realLiteral 0)) = _
  rw [realFnTangent_eval]
  show Measure.dirac _ ((realFunction function jet.1, mul (realFnSlope function jet.1) jet.2),
    (base.realLiteral 1, base.realLiteral 0)) = _
  rw [jetEq, callSlope]

end RePPL.Ag.Continuous.ADEV
