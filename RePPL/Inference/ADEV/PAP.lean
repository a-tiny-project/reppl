module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Rules
public import RePPL.Inference.ADEV.PAP.Compatibility
public import RePPL.Ch.Meaning.Reading.PAP
public import Probability.Analysis.PAP.Lebesgue
meta import Trust.Claim

@[expose] public section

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
reals are continuous at zero, and the curve stays in the ball. A clamp reads
the same way the two comparisons of its operand with zero. Where both are false
the operand is zero on a ball, and else it is nonzero. A classifier reads its
operand against its carrier's boundary the same way.

A classified case's arm reads an environment that is a function of the outer
reals: the payload is the scrutinee's. In the arm's own reals that environment
lies on a graph, a null set, so the sites are proved through a `Chart`: on the
part of the outer domain where the scrutinee takes the arm, a represented map
sends the outer reals to the arm's reals. Almost every point of the part has a
ball inside it, the arm's `Steady` facts are read from the outer environment,
and a context's own domain is the chart of the identity.

A return's generated program draws its value's dual, and a library call's draws
the call's value with the chain rule's tangent. At a coordinate dual either is
surely the program's value and its intensional derivative. A call needs its
slope to be its derivative, which `PartialSmooth` names. The two library calls,
the exponential and π, are smooth everywhere. A bind is
not covered. Its rule asks the continuation along every related curve of the
extended context, and a continuation that compares the bound value with the
constant that the source returns is not admissible anywhere.
-/

set_option autoImplicit false

open Probability.Measure
open Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector (carrier ball addVector zeroVector ball_mono ball_center pairVector)
open Probability.Analysis.Real.PowerSeries
open Probability.Analysis.PAP
open Probability.Measure.Real (volumePi)
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.PAP RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Reading.PAP RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

namespace RePPL.Inference.ADEV.PAP

/-! ### Coordinates of environments -/

/-- A real's dual with a tangent: the real read in its primal domain beside
the tangent when the domain has a primal, and the real as it is when it does
not, which the transform holds fixed. -/
def realDual (domain : Domain) :
    (primal : Option Domain) →
      (∀ wider, primal = some wider → domain ≤ wider) →
      (Ty.real domain).denote base →
      selection.Carrier →
      (Dual.Core.dualReal domain primal).denote base
  | some wider, widens, value, tangent =>
      (⟨value.val, base.mono (widens wider rfl) value.property⟩,
        Carrier.Stock.Real.realLift tangent)
  | none, _, value, _ => value

/-- A value's dual with a tangent: a real pairs with the tangent in the primal
domain `Domain.dualPrimal` names, a real with no primal stays as it is, and so
does the unit. -/
def scalarDual :
    {ty : Ty} → Scalar ty → ty.denote base → selection.Carrier → (Dual.Core.dualTy ty).denote base
  | _, .real domain, value, tangent =>
      realDual domain domain.dualPrimal (fun _ primal => Domain.dualPrimal_le primal) value tangent
  | _, .unit, value, _ => value

/-- A tangent a real's dual can carry: any tangent when the domain has a
primal, and only zero when it does not. -/
def RealFixed : Option Domain → selection.Carrier → Prop
  | some _, _ => True
  | none, tangent => tangent = zero

/-- A tangent the transform can carry: what the real's dual carries, and only
zero at the unit. -/
def ScalarFixed : {ty : Ty} → Scalar ty → selection.Carrier → Prop
  | _, .real domain, tangent => RealFixed domain.dualPrimal tangent
  | _, .unit, tangent => tangent = zero

private theorem near_of_slope {function : selection.Carrier → selection.Carrier}
    {slope radius : selection.Carrier} (positive : lt zero radius)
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

private theorem real_near_start (domain : Domain) {radius : selection.Carrier}
    (positive : lt zero radius) :
    (primal : Option Domain) →
      {curve : selection.Carrier → (Ty.real domain).denote base} →
      {dual : (Dual.Core.dualReal domain primal).denote base} →
      Dual.Relation.RelatedReal .two domain primal curve dual →
      NearZero fun step => lt (abs (sub (curve step).val (curve zero).val)) radius
  | some _, _, _, related => near_of_slope positive related.2
  | none, curve, _, related =>
      NearZero.mono related.1 fun step (equal : curve step = curve zero) => by
        show lt (abs (sub (curve step).val (curve zero).val)) radius
        rw [equal, sub_self, abs_zero]
        exact positive

/-- A related curve's real stays within any radius of its start near zero. -/
theorem scalar_near_start {ty : Ty} (scalar : Scalar ty)
    {curve : selection.Carrier → ty.denote base} {dual : (Dual.Core.dualTy ty).denote base}
    (related : Dual.Relation.Related .two ty curve dual) {radius : selection.Carrier}
    (positive : lt zero radius) :
    NearZero fun step =>
      lt (abs (sub (scalar.toReal (curve step)) (scalar.toReal (curve zero)))) radius := by
  cases scalar with
  | real domain => exact real_near_start domain positive domain.dualPrimal related
  | unit =>
      refine NearZero.mono related.1 fun step _ => ?_
      show lt (abs (sub zero zero)) radius
      rw [sub_self, abs_zero]
      exact positive

private theorem real_line_related (domain : Domain) {start slope : selection.Carrier} :
    (primal : Option Domain) →
      (widens : ∀ wider, primal = some wider → domain ≤ wider) →
      {curve : selection.Carrier → (Ty.real domain).denote base} →
      RealFixed primal slope →
      HasDerivative (fun step => (curve step).val) zero slope →
      (NearZero fun step => (curve step).val = line start slope step) →
      Dual.Relation.RelatedReal .two domain primal curve
        (realDual domain primal widens (curve zero) slope)
  | some _, _, _, _, moves, _ => ⟨rfl, moves⟩
  | none, _, _, fixed, _, near => by
      have still (step : selection.Carrier) : line start slope step = start := by
        show add start (mul slope step) = start
        rw [show slope = zero from fixed, zero_mul, add_zero]
      refine ⟨near.mono fun step equal => Subtype.ext ?_, rfl⟩
      exact (equal.trans (still step)).trans (near.at_zero.trans (still zero)).symm

/-- A curve whose real runs along a line near zero is related to the dual with
the line's slope, when the slope is one the carrier can carry. -/
theorem scalar_line_related {ty : Ty} (scalar : Scalar ty)
    {curve : selection.Carrier → ty.denote base} {start slope : selection.Carrier}
    (fixed : ScalarFixed scalar slope)
    (near : NearZero fun step => scalar.toReal (curve step) = line start slope step) :
    Dual.Relation.Related .two ty curve (scalarDual scalar (curve zero) slope) := by
  have moves : HasDerivative (fun step => scalar.toReal (curve step)) zero slope :=
    (Dual.line_slope start slope).congr_near_zero (near.mono fun _ equal => equal.symm)
  cases scalar with
  | real domain => exact real_line_related domain domain.dualPrimal _ fixed moves near
  | unit => exact ⟨near.mono fun _ _ => rfl, rfl⟩

end RePPL.Inference.ADEV.PAP

namespace RePPL.Ch.Semantics.ScalarContext

open RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.PAP

/-- The reals an environment stands for, the inverse of `environment`. -/
def _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.point :
    {context : Ctx} → ScalarContext context → Env base context → carrier context.length
  | [], _, _ => fun index => index.elim0
  | _ :: _, scalars, environment =>
      pairVector (point scalars.2 environment.2) fun _ => scalars.1.toReal environment.1

private theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.pairVector_castAdd
    {dimension : Nat} (point : carrier dimension) (value : carrier 1) (index : Fin dimension) :
    pairVector point value (Fin.castAdd 1 index) = point index :=
  congrFun (ScalarContext.front_pairVector point value) index

theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.point_domain :
    {context : Ctx} →
      (scalars : ScalarContext context) →
      (environment : Env base context) →
      scalars.domain (scalars.point environment)
  | [], _, _ => True.intro
  | _ :: _, scalars, environment => by
      refine ⟨?_, ?_⟩
      · show scalars.2.domain (ScalarContext.front (pairVector _ _))
        rw [ScalarContext.front_pairVector]
        exact point_domain scalars.2 environment.2
      · show scalars.1.domain (pairVector _ _ (Fin.last _))
        rw [ScalarContext.pairVector_last]
        exact Scalar.toReal_domain scalars.1 environment.1

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.environment_point :
    {context : Ctx} →
      (scalars : ScalarContext context) →
      (environment : Env base context) →
      scalars.environment (scalars.point environment) (scalars.point_domain environment) =
        environment
  | [], _, _ => rfl
  | _ :: _, scalars, environment =>
      (ScalarContext.environment_extend scalars.1 scalars.2 (scalars.2.point_domain environment.2)
          rfl _).trans
        (congrArg (Prod.mk environment.1) (environment_point scalars.2 environment.2))

@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.point_environment :
    {context : Ctx} →
      (scalars : ScalarContext context) →
      (point : carrier context.length) →
      (member : scalars.domain point) →
      scalars.point (scalars.environment point member) = point
  | [], _, _, _ => funext fun index => index.elim0
  | _ :: rest, scalars, point, member => by
      funext index
      induction index using Fin.addCases with
      | left index =>
          exact (ScalarContext.pairVector_castAdd _ _ index).trans
            (congrFun (point_environment scalars.2 (ScalarContext.front point) member.1) index)
      | right index =>
          have last : Fin.natAdd rest.length index = Fin.last rest.length := by
            rw [fin_one_eq_zero index]
            rfl
          show pairVector _ _ _ = _
          rw [last, ScalarContext.pairVector_last]
          exact Scalar.toReal_ofReal scalars.1 _ member.2

/-- A related curve's reals stay in every ball around their start near zero. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.near_start :
    {context : Ctx} →
      (scalars : ScalarContext context) →
      {curve : selection.Carrier → Env base context} →
      {dual : Env base (dualCtx context)} →
      EnvRelated .two context curve dual →
      {radius : selection.Carrier} →
      lt zero radius →
      NearZero fun step => ball (scalars.point (curve zero)) radius (scalars.point (curve step))
  | [], _, _, _, _, _, _ => NearZero.of_forall fun _ index => index.elim0
  | _ :: rest, scalars, _, _, related, _, positive => by
      refine ((scalar_near_start scalars.1 related.1 positive).and
          (near_start scalars.2 related.2 positive)).mono
        fun step close index => ?_
      induction index using Fin.addCases with
      | left index =>
          show lt
            (abs
              (sub (pairVector _ _ (Fin.castAdd 1 index)) (pairVector _ _ (Fin.castAdd 1 index))))
            _
          rw [ScalarContext.pairVector_castAdd, ScalarContext.pairVector_castAdd]
          exact close.2 index
      | right index =>
          have last : Fin.natAdd rest.length index = Fin.last rest.length := by
            rw [fin_one_eq_zero index]
            rfl
          show lt (abs (sub (pairVector _ _ _) (pairVector _ _ _))) _
          rw [last, ScalarContext.pairVector_last, ScalarContext.pairVector_last]
          exact close.1

/-- The dual of an environment with one tangent per coordinate. -/
def _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.dual :
    {context : Ctx} →
      ScalarContext context →
      Env base context →
      carrier context.length →
      Env base (dualCtx context)
  | [], _, _, _ => ()
  | _ :: _, scalars, environment, direction =>
      (scalarDual scalars.1 environment.1 (direction (Fin.last _)),
        dual scalars.2 environment.2 (ScalarContext.front direction))

/-- A direction the transform can carry at every coordinate. -/
def _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.Fixed :
    {context : Ctx} → ScalarContext context → carrier context.length → Prop
  | [], _, _ => True
  | _ :: _, scalars, direction =>
      ScalarFixed scalars.1 (direction (Fin.last _)) ∧
        Fixed scalars.2 (ScalarContext.front direction)

/-- The line through a vector in a direction. -/
noncomputable def _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.lineVector {dimension : Nat}
    (point direction : carrier dimension) (step : selection.Carrier) : carrier dimension :=
  fun index => line (point index) (direction index) step

/-- A curve of environments that runs along a line of the domain near zero is
related to the dual with the line's direction. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.line_related :
    {context : Ctx} →
      (scalars : ScalarContext context) →
      (point direction : carrier context.length) →
      scalars.Fixed direction →
      {curve : selection.Carrier → Env base context} →
      NearZero (fun step =>
        ∃ inside : scalars.domain (ScalarContext.lineVector point direction step),
          curve step = scalars.environment _ inside) →
      EnvRelated .two context curve (scalars.dual (curve zero) direction)
  | [], _, _, _, _, _, _ => True.intro
  | _ :: _, scalars, point, direction, fixed, curve, near =>
      ⟨scalar_line_related scalars.1 fixed.1
          (near.mono fun _ ⟨inside, equal⟩ =>
            (congrArg (fun environment => scalars.1.toReal environment.1) equal).trans
              (Scalar.toReal_ofReal scalars.1 _ inside.2)),
        line_related scalars.2 (ScalarContext.front point) (ScalarContext.front direction) fixed.2
          (curve := fun step => (curve step).2)
          (near.mono fun _ ⟨inside, equal⟩ => ⟨inside.1, congrArg Prod.snd equal⟩)⟩

/-- Every environment of a ball around a point of the domain satisfies a
property. -/
def _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.OnBall {context : Ctx}
    (scalars : ScalarContext context) (property : Env base context → Prop)
    (point : carrier context.length) : Prop :=
  ∃ radius,
    lt zero radius ∧
      ∀ other (inside : scalars.domain other),
        ball point radius other → property (scalars.environment other inside)

theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.OnBall.and {context : Ctx}
    {scalars : ScalarContext context} {first second : Env base context → Prop}
    {point : carrier context.length} (left : scalars.OnBall first point)
    (right : scalars.OnBall second point) :
    scalars.OnBall (fun environment => first environment ∧ second environment) point := by
  obtain ⟨leftRadius, leftPositive, leftHolds⟩ := left
  obtain ⟨rightRadius, rightPositive, rightHolds⟩ := right
  rcases le_total leftRadius rightRadius with smaller | larger
  · exact ⟨leftRadius, leftPositive,
      fun other inside near =>
        ⟨leftHolds other inside near, rightHolds other inside (ball_mono smaller near)⟩⟩
  · exact ⟨rightRadius, rightPositive,
      fun other inside near =>
        ⟨leftHolds other inside (ball_mono larger near), rightHolds other inside near⟩⟩

theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.OnBall.mono {context : Ctx}
    {scalars : ScalarContext context} {first second : Env base context → Prop}
    {point : carrier context.length} (holds : scalars.OnBall first point)
    (entails : ∀ environment, first environment → second environment) :
    scalars.OnBall second point :=
  let ⟨radius, positive, inside⟩ := holds
  ⟨radius, positive, fun other member near => entails _ (inside other member near)⟩

/-- A reading that is constant on a ball around a point of the domain is steady
at the point. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.steady {context : Ctx}
    {α : Type} (scalars : ScalarContext context) {reading : Env base context → α}
    {point : carrier context.length} (member : scalars.domain point) {radius : selection.Carrier}
    (positive : lt zero radius)
    (constant : ∀ other (inside : scalars.domain other),
      ball point radius other →
        reading (scalars.environment other inside) = reading (scalars.environment point member)) :
    Steady .two reading (scalars.environment point member) := by
  intro curve dual related start
  refine (scalars.near_start related positive).mono fun step near => ?_
  rw [start, ScalarContext.point_environment] at near
  show reading (curve step) = reading (curve zero)
  rw [← ScalarContext.environment_point scalars (curve step), constant _ _ near, start]

/-- A reading constant on a ball is steady at every point of the ball. -/
theorem _root_.RePPL.Ch.Meaning.Reading.PAP.ScalarContext.steady_within {context : Ctx} {α : Type}
    (scalars : ScalarContext context) {reading : Env base context → α} {value : α}
    {point : carrier context.length} {radius : selection.Carrier}
    (constant : ∀ other (inside : scalars.domain other),
      ball point radius other → reading (scalars.environment other inside) = value)
    {other : carrier context.length} (inside : scalars.domain other)
    (near : ball point radius other) : Steady .two reading (scalars.environment other inside) := by
  obtain ⟨width, positive, within⟩ := ball_open point radius other near
  exact scalars.steady inside positive fun nearby nearbyInside close =>
    (constant nearby nearbyInside (within nearby close)).trans (constant other inside near).symm

end RePPL.Ch.Semantics.ScalarContext

namespace RePPL.Inference.ADEV.PAP

/-! ### Sites almost everywhere -/

/-- Almost every point of a set has a ball on which a Boolean PAP reading is
constant: each fibre is c-analytic, so almost every point of it has a ball
inside it. -/
@[trust_claim] theorem bool_steady_ae {dimension : Nat} {domain : Set (carrier dimension)}
    {reading : (point : carrier dimension) → domain point → Bool}
    (pap : Output.bool.PAP domain reading) :
    (volumePi dimension).AE fun point =>
      ∀ member : domain point,
        ∃ radius,
          lt zero radius ∧
            ∀ other,
              ball point radius other →
                ∃ inside : domain other, reading other inside = reading point member := by
  obtain ⟨trueAnalytic, falseAnalytic⟩ := pap
  obtain ⟨identity⟩ := identity_representation (analytic_set_univ dimension)
  have fibre (value : Bool) (analytic : CAnalytic fun point =>
    ∃ member, reading point member = value) :=
    (identity.restrict analytic).intensionalDerivative_ae (volumePi_null_analytic_zeros dimension)
  refine ((fibre true trueAnalytic).and (fibre false falseAnalytic)).mono fun point holds member =>
    ?_
  cases reads : reading point member with
  | true =>
      obtain ⟨radius, positive, inside⟩ := (holds.1 ⟨True.intro, member, reads⟩).1
      exact ⟨radius, positive, fun other near => (inside other near).2⟩
  | false =>
      obtain ⟨radius, positive, inside⟩ := (holds.2 ⟨True.intro, member, reads⟩).1
      exact ⟨radius, positive, fun other near => (inside other near).2⟩

private theorem ball_min {dimension : Nat} {point : carrier dimension}
    {first second : carrier dimension → Prop}
    (left : ∃ radius, lt zero radius ∧ ∀ other, ball point radius other → first other)
    (right : ∃ radius, lt zero radius ∧ ∀ other, ball point radius other → second other) :
    ∃ radius, lt zero radius ∧ ∀ other, ball point radius other → first other ∧ second other := by
  obtain ⟨leftRadius, leftPositive, leftHolds⟩ := left
  obtain ⟨rightRadius, rightPositive, rightHolds⟩ := right
  rcases le_total leftRadius rightRadius with smaller | larger
  · exact ⟨leftRadius, leftPositive,
      fun other near => ⟨leftHolds other near, rightHolds other (ball_mono smaller near)⟩⟩
  · exact ⟨rightRadius, rightPositive,
      fun other near => ⟨leftHolds other (ball_mono larger near), rightHolds other near⟩⟩

variable {outer context : Ctx}

/-- A context's environments read from an outer context's reals. On a part of
the outer domain, a represented map lands in the inner domain, and the outer
environment's reading is the inner environment of the map's image. A context's
own domain is one chart; a classified case's arm is charted on the part where
its scrutinee takes the arm, with the payload's real as a new coordinate. The
arm's environment is a function of the outer reals there, so its own domain,
of one more dimension, would meet it in a null set. -/
structure Chart (outer context : Ctx) where
  top : ScalarContext outer
  part : Set (carrier outer.length)
  inside : ∀ point, part point → top.domain point
  lift : Env base outer → Env base context
  inner : ScalarContext context
  map : carrier outer.length → carrier context.length
  representation : PAPRepresentation part map
  lands : ∀ point, part point → inner.domain (map point)
  reads : ∀ point (member : part point),
    lift (top.environment point (inside point member)) =
      inner.environment (map point) (lands point member)

namespace Chart

/-- A context's domain, read through the identity. -/
noncomputable def self (scalars : ScalarContext context) : Chart context context where
  top := scalars
  part := scalars.domain
  inside := fun _ member => member
  lift := fun environment => environment
  inner := scalars
  map := fun point => point
  representation := Classical.choice (identity_representation scalars.domain_analytic)
  lands := fun _ member => member
  reads := fun _ _ => rfl

/-- The part is c-analytic: its representation's pieces cover it. -/
theorem part_analytic (chart : Chart outer context) : CAnalytic chart.part :=
  ⟨chart.representation.pieces, chart.representation.analytic, chart.representation.cover⟩

/-- A ball around a point lies in the part, and every environment of it
satisfies a property. -/
def OnBall (chart : Chart outer context) (property : Env base outer → Prop)
    (point : carrier outer.length) : Prop :=
  ∃ radius,
    lt zero radius ∧
      ∀ other,
        ball point radius other →
          ∃ member : chart.part other,
            property (chart.top.environment other (chart.inside other member))

theorem OnBall.and {chart : Chart outer context} {first second : Env base outer → Prop}
    {point : carrier outer.length} (left : chart.OnBall first point)
    (right : chart.OnBall second point) :
    chart.OnBall (fun environment => first environment ∧ second environment) point := by
  obtain ⟨radius, positive, both⟩ := ball_min left right
  exact ⟨radius, positive, fun other near =>
    let ⟨⟨member, holds⟩, ⟨_, otherHolds⟩⟩ := both other near
    ⟨member, holds, otherHolds⟩⟩

theorem OnBall.mono {chart : Chart outer context} {first second : Env base outer → Prop}
    {point : carrier outer.length} (holds : chart.OnBall first point)
    (entails : ∀ environment, first environment → second environment) : chart.OnBall second point :=
  let ⟨radius, positive, inside⟩ := holds
  ⟨radius, positive, fun other near =>
    let ⟨member, held⟩ := inside other near
    ⟨member, entails _ held⟩⟩

/-- A reading constant on a ball inside the part is steady at every point of
the ball: a related curve of outer environments stays in the ball near zero. -/
theorem steady_within (chart : Chart outer context) {α : Type} {reading : Env base outer → α}
    {value : α} {point : carrier outer.length} {radius : selection.Carrier}
    (constant : ∀ other,
      ball point radius other →
        ∃ member : chart.part other,
          reading (chart.top.environment other (chart.inside other member)) = value)
    {other : carrier outer.length} (member : chart.part other) (near : ball point radius other) :
    Dual.Admissibility.Steady .two reading
      (chart.top.environment other (chart.inside other member)) :=
  chart.top.steady_within (fun nearby _ close =>
      let ⟨_, equal⟩ := constant nearby close
      equal) (chart.inside other member) near

/-- Almost every point of the part has a ball inside it. -/
theorem interior_ae (chart : Chart outer context) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        ∃ radius, lt zero radius ∧ ∀ other, ball point radius other → chart.part other :=
  (chart.representation.intensionalDerivative_ae (volumePi_null_analytic_zeros _)).mono
    fun _ holds member => (holds member).1

/-- A fragment value read through the chart is PAP on the part. -/
theorem value_pap {ty : Ty} (chart : Chart outer context) (value : context ⊢ ty)
    (fragment : value.NumericFragment) (pure : Pure value) (output : Output ty) :
    output.PAP chart.part fun point member =>
      value.eval base pure (chart.lift (chart.top.environment point (chart.inside point member))) :=
  Output.PAP.comp (Phrase.value_pap chart.inner value fragment pure output) chart.part_analytic
    chart.representation chart.lands fun point member =>
      congrArg (value.eval base pure) (chart.reads point member)

/-- A fragment test read through the chart is constant on a ball inside the
part around almost every point of it. -/
theorem test_ae (chart : Chart outer context) (test : context ⊢ 𝔹) (fragment : test.NumericFragment)
    (pure : Pure test) :
    (volumePi outer.length).AE fun point =>
      ∀ member : chart.part point,
        chart.OnBall
          (fun environment =>
            test.eval base pure (chart.lift environment) =
              test.eval base pure
                (chart.lift (chart.top.environment point (chart.inside point member))))
          point :=
  bool_steady_ae (chart.value_pap test fragment pure .bool)

private theorem not_lt_of_realLt {left right : selection.Carrier}
    (fails : base.lt left right = false) : ¬lt left right :=
  fun less => Bool.false_ne_true (fails.symm.trans (Dual.realLt_true less))

private theorem eq_of_realLt {value bound : selection.Carrier} (below : base.lt value bound = false)
    (above : base.lt bound value = false) : value = bound := by
  refine Classical.byContradiction fun apart => ?_
  rcases lt_or_lt_of_ne apart with less | more
  · exact not_lt_of_realLt below less
  · exact not_lt_of_realLt above more

/-- A real operand read through the chart is off a rational bound or steady on
a ball around almost every point of the part. Its two comparisons with the
bound are constant on the ball, and where both fail at one point they fail at
every point, so the operand is the bound on the ball. -/
theorem apart_ae (chart : Chart outer context) (operand : context ⊢ ℝ)
    (fragment : operand.NumericFragment) (pure : Pure operand) (bound : Rat) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall
          (fun environment =>
            (operand.eval base pure (chart.lift environment)).val ≠ selection.ofRat bound ∨
              Dual.Admissibility.Steady .two
                (fun outer => (operand.eval base pure (chart.lift outer)).val) environment)
          point := by
  let below : context ⊢ 𝔹 := .binary (.lt .all) operand (.rat .all ⟨bound, rfl⟩)
  let above : context ⊢ 𝔹 := .binary (.lt .all) (.rat .all ⟨bound, rfl⟩) operand
  refine ((chart.test_ae below ⟨fragment, True.intro⟩ (Bool.and_eq_true_iff.mpr ⟨pure, rfl⟩)).and
      (chart.test_ae above ⟨True.intro, fragment⟩ (Bool.and_eq_true_iff.mpr ⟨rfl, pure⟩))).mono
    fun point holds member => ?_
  obtain ⟨radius, positive, both⟩ := (holds.1 member).and (holds.2 member)
  have belowEval : ∀ (belowPure : Pure below) environment,
      below.eval base belowPure environment =
        base.lt (operand.eval base pure environment).val (selection.ofRat bound) := fun _ _ => by
    simp only [below, phrase_eval, BinaryOp.eval] <;> rfl
  have aboveEval : ∀ (abovePure : Pure above) environment,
      above.eval base abovePure environment =
        base.lt (selection.ofRat bound) (operand.eval base pure environment).val := fun _ _ => by
    simp only [above, phrase_eval, BinaryOp.eval] <;> rfl
  refine ⟨radius, positive, fun other near => ?_⟩
  obtain ⟨otherMember, otherBoth⟩ := both other near
  refine ⟨otherMember, ?_⟩
  by_cases atBound : (operand.eval base pure
      (chart.lift (chart.top.environment other (chart.inside other otherMember)))).val =
    selection.ofRat bound
  · have tests : base.lt
            (operand.eval base pure
              (chart.lift (chart.top.environment other (chart.inside other otherMember)))).val
            (selection.ofRat bound) = false ∧
        base.lt (selection.ofRat bound)
            (operand.eval base pure
              (chart.lift (chart.top.environment other (chart.inside other otherMember)))).val =
          false := by
      rw [atBound]
      exact ⟨Dual.realLt_false (lt_irrefl _), Dual.realLt_false (lt_irrefl _)⟩
    refine .inr (chart.steady_within (value := selection.ofRat bound) (fun nearby close => ?_)
      otherMember near)
    obtain ⟨nearbyMember, nearbyBoth⟩ := both nearby close
    exact ⟨nearbyMember,
      eq_of_realLt
        ((belowEval _ _).symm.trans
          (nearbyBoth.1.trans (otherBoth.1.symm.trans ((belowEval _ _).trans tests.1))))
        ((aboveEval _ _).symm.trans
          (nearbyBoth.2.trans (otherBoth.2.symm.trans ((aboveEval _ _).trans tests.2))))⟩
  · exact .inl atBound

/-- A real operand read through the chart is nonzero or steady on a ball
around almost every point of the part. -/
@[trust_claim] theorem vanishing_ae (chart : Chart outer context) (operand : context ⊢ ℝ)
    (fragment : operand.NumericFragment) (pure : Pure operand) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall
          (fun environment =>
            (operand.eval base pure (chart.lift environment)).val ≠ zero ∨
              Dual.Admissibility.Steady .two
                (fun outer => (operand.eval base pure (chart.lift outer)).val) environment)
          point := by
  have apart := chart.apart_ae operand fragment pure 0
  rw [ofRat_zero] at apart
  exact apart

/-- An arm of a classified case, charted on the part of a chart where its
carrier's real is read: the chart's map extended by that real, and the arm's
environment the payload beside the chart's. -/
noncomputable def arm (chart : Chart outer context) {payload : Ty} (scalar : Scalar payload)
    {value : carrier outer.length → carrier 1}
    (valueRepresentation : PAPRepresentation chart.part value) (taken : Set (carrier outer.length))
    (takenAnalytic : CAnalytic fun point => chart.part point ∧ taken point)
    (holds : ∀ point, chart.part point → taken point → scalar.domain (value point 0))
    (lift : Env base outer → Env base (payload :: context))
    (reads : ∀ point (member : chart.part point) (inside : taken point),
      lift (chart.top.environment point (chart.inside point member)) =
        (scalar.ofReal (value point 0) (holds point member inside),
          chart.lift (chart.top.environment point (chart.inside point member)))) :
    Chart outer (payload :: context) where
  top := chart.top
  part := fun point => chart.part point ∧ taken point
  inside := fun point member => chart.inside point member.1
  lift := lift
  inner := (scalar, chart.inner)
  map := fun point => pairVector (chart.map point) (value point)
  representation := Classical.choice (representation_of_iff
    (fun _ => ⟨And.right, fun member => ⟨⟨member.1, member.1⟩, member⟩⟩)
    ((chart.representation.pair valueRepresentation).restrict takenAnalytic))
  lands := fun point member =>
    ScalarContext.extend_domain scalar chart.inner (chart.lands point member.1)
      (holds point member.1 member.2)
  reads := fun point member => by
    show lift (chart.top.environment point (chart.inside point member.1)) = _
    rw [reads point member.1 member.2, chart.reads point member.1]
    exact (ScalarContext.environment_extend scalar chart.inner (chart.lands point member.1)
      (Scalar.toReal_ofReal scalar _ (holds point member.1 member.2)).symm _).symm

/-- The constant map is represented on the part. -/
theorem constant (chart : Chart outer context) {target : Nat} (value : carrier target) :
    Nonempty (PAPRepresentation chart.part fun _ => value) := by
  obtain ⟨constant⟩ := constant_representation (analytic_set_univ context.length) value
  exact representation_of_iff (fun _ => ⟨And.left, fun member => ⟨member, True.intro⟩⟩)
    (chart.representation.comp constant)

end Chart

/-- What the site theorem states at each judgment. Through every chart, a
fragment value is admissible on a ball inside the chart's part around almost
every point of it. -/
def AdmissibleMotive {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Prop
  | .val _, phrase =>
      ∀ {outer : Ctx} (chart : Chart outer context) (pure : Pure phrase),
        (volumePi outer.length).AE fun point =>
          chart.part point →
            chart.OnBall (Dual.Admissibility.AdmissibleVia .two chart.lift phrase pure) point
  | .code _ _, _ => True
  | .args _, _ => True

private theorem trivially {ty : Ty} (value : context ⊢ ty) (pure : Pure value)
    (chart : Chart outer context)
    (always : ∀ environment,
      Dual.Admissibility.AdmissibleVia .two chart.lift value pure environment) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall (Dual.Admissibility.AdmissibleVia .two chart.lift value pure) point :=
  chart.interior_ae.mono fun _ interior member =>
    let ⟨radius, positive, inside⟩ := interior member
    ⟨radius, positive, fun other near => ⟨inside other near, always _⟩⟩

/-- The site theorem at a unary row, from its operand's. The clamp adds its
vanishing fact, which fails only on a null set. -/
theorem UnaryOp.admissible_ae {argument result : Ty} (op : UnaryOp argument result)
    (operand : context ⊢ argument) (fragment : (Phrase.unary op operand).ADEVCompatible)
    (chart : Chart outer context) (pure : Pure (Phrase.unary op operand))
    (child : (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall (Dual.Admissibility.AdmissibleVia .two chart.lift operand pure) point) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall
          (Dual.Admissibility.AdmissibleVia .two chart.lift (Phrase.unary op operand) pure)
          point := by
  cases op with
  | widen => exact child
  | clamp =>
      exact (child.and (chart.vanishing_ae operand fragment.operand.semantic pure)).mono
        fun _ holds member => (holds.1 member).and (holds.2 member)
  | classify => exact fragment.1.1.elim
  | sqrt row =>
      rename_i d r
      cases d <;> cases r <;> cases row <;> first | exact child | cases fragment.1.1
  | exp | log | log1p | neg | sin | cos | atan | logNormalCdf | tanh => exact child
  | natToReal | natFloor | lgamma => exact fragment.1.1.elim
  | normalCdf | logistic => exact fragment.1.2.elim

/-- The site theorem at a classifier, from its operand's. The classifier adds
that its operand is off the carrier's boundary, which fails only on a null
set. -/
theorem UnaryOp.classifier_admissible_ae {payload : Ty}
    (op : UnaryOp (ty% ℝ) (.sum (ty% Unit) payload)) (moves : op.TangentCompatible)
    (operand : context ⊢ ℝ) (fragment : operand.ADEVCompatible) (chart : Chart outer context)
    (pure : Pure (Phrase.unary op operand))
    (child : (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall (Dual.Admissibility.AdmissibleVia .two chart.lift operand pure) point) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall
          (Dual.Admissibility.AdmissibleVia .two chart.lift (Phrase.unary op operand) pure)
          point := by
  cases op with
  | classify d =>
      cases d with
      | all => exact child
      | nonneg | positive | nonzero =>
          exact (child.and (chart.vanishing_ae operand fragment.semantic pure)).mono
            fun _ holds member => (holds.1 member).and (holds.2 member)
      | aboveMinusOne =>
          exact (child.and (chart.apart_ae operand fragment.semantic pure (-1))).mono
            fun _ holds member => (holds.1 member).and (holds.2 member)
      | unitInterval => exact (Bool.false_ne_true moves).elim

/-- The site theorem at a binary row, from its operands'. A real comparison adds
its test's fact, which fails only on a null set. -/
theorem BinaryOp.admissible_ae {leftType rightType result : Ty}
    (op : BinaryOp leftType rightType result) (left : context ⊢ leftType)
    (right : context ⊢ rightType) (fragment : (Phrase.binary op left right).ADEVCompatible)
    (chart : Chart outer context) (pure : Pure (Phrase.binary op left right))
    (leftAdmissible : (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall (Dual.Admissibility.AdmissibleVia .two chart.lift left (Pure.left pure)) point)
    (rightAdmissible : (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall (Dual.Admissibility.AdmissibleVia .two chart.lift right (Pure.right pure))
          point) :
    (volumePi outer.length).AE fun point =>
      chart.part point →
        chart.OnBall
          (Dual.Admissibility.AdmissibleVia .two chart.lift (Phrase.binary op left right) pure)
          point := by
  have both := leftAdmissible.and rightAdmissible
  have plain := both.mono fun _ holds member => (holds.1 member).and (holds.2 member)
  cases op with
  | add _ | mul _ | div _ | sub => exact plain
  | natEq | natAdd | natSub | natMul | natDiv | natMod | natLt => exact fragment.elim
  | lt d =>
      cases d
      case unitInterval => exact plain
      all_goals
        refine (plain.and (chart.test_ae (.binary (.lt _) left right) fragment.semantic pure)).mono
          fun point holds member => ?_
        obtain ⟨radius, positive, inside⟩ := (holds.1 member).and (holds.2 member)
        refine ⟨radius, positive, fun other near => ?_⟩
        obtain ⟨otherMember, admits⟩ := inside other near
        exact ⟨otherMember, admits.1.1, admits.1.2, .inr (chart.steady_within
          (fun nearby close =>
            let ⟨nearbyMember, nearbyAdmits⟩ := inside nearby close
            ⟨nearbyMember, by
              have steady := nearbyAdmits.2
              simp only [phrase_eval, BinaryOp.eval] at steady
              exact steady⟩) otherMember near)⟩

private abbrev AdmissibleFragment {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  phrase.ADEVCompatible → AdmissibleMotive phrase

/-- The site theorem at a classified case, from its operand's and its arms'.
Each arm is charted on the part where the operand's real lies in its carrier,
and almost every point of the chart's part lies in one of the two with a ball
inside it, where the scrutinee takes that arm throughout. -/
private theorem value_cases_ae {payload ty : Ty} (op : UnaryOp (ty% ℝ) (.sum (ty% Unit) payload))
    (moves : op.TangentCompatible) (operand : context ⊢ ℝ)
    (left : Phrase ((ty% Unit) :: context) (.val ty))
    (right : Phrase (payload :: context) (.val ty)) (operandFragment : operand.ADEVCompatible)
    (operandAdmissible : AdmissibleFragment operand) (leftAdmissible : AdmissibleMotive left)
    (rightAdmissible : AdmissibleMotive right) :
    AdmissibleMotive (Phrase.valueSumCases (Phrase.unary op operand) left right) := by
  intro outer chart pure
  have operandPure : Pure operand := Pure.left pure
  obtain ⟨function, ⟨representation⟩, agrees⟩ :=
    (chart.value_pap operand operandFragment.semantic operandPure (.scalar (.real .all))).representation
  have operandEqual : ∀ point (member : chart.part point),
      function point 0 =
        (operand.eval base operandPure
          (chart.lift
            (chart.top.environment point (chart.inside point member)))).val := fun point member =>
              congrFun (agrees point member) 0
  have takesRight : ∀ point (member : chart.part point)
      (takes : op.payloadScalar.domain (function point 0)),
      (Phrase.unary op operand).eval base (Pure.left pure)
          (chart.lift (chart.top.environment point (chart.inside point member))) =
        Sum.inr (op.payloadScalar.ofReal (function point 0) takes) := by
    intro point member takes
    have within : op.payloadScalar.domain (operand.eval base operandPure
      (chart.lift (chart.top.environment point (chart.inside point member)))).val :=
      operandEqual point member ▸ takes
    simp only [phrase_eval]
    rw [op.classify_inr within]
    exact congrArg Sum.inr
      (Scalar.ofReal_of_eq _
        ((operandEqual point member).trans (Scalar.toReal_ofReal _ _ within).symm) takes).symm
  have takesLeft : ∀ point (member : chart.part point)
      (fails : ¬op.payloadScalar.domain (function point 0)),
      (Phrase.unary op operand).eval base (Pure.left pure)
          (chart.lift (chart.top.environment point (chart.inside point member))) = Sum.inl () := by
    intro point member fails
    have outside : ¬op.payloadScalar.domain (operand.eval base operandPure
        (chart.lift (chart.top.environment point (chart.inside point member)))).val := fun within =>
          fails (operandEqual point member ▸ within)
    simp only [phrase_eval]
    exact op.classify_inl outside
  have rightAdmits : (volumePi outer.length).AE fun point =>
    chart.part point →
      op.payloadScalar.domain (function point 0) →
      ∃ radius,
        lt zero radius ∧
          ∀ other,
            ball point radius other →
              ∃ member : chart.part other,
                op.payloadScalar.domain (function other 0) ∧
                  ∀ value,
                    (Phrase.unary op operand).eval base (Pure.left pure)
                          (chart.lift (chart.top.environment other (chart.inside other member))) =
                        Sum.inr value →
                      Dual.Admissibility.AdmissibleVia .two
                        (Dual.Admissibility.armRight chart.lift (Phrase.unary op operand)
                          (Pure.left pure) ⟨value⟩)
                        right (Pure.right (Pure.right pure))
                        (chart.top.environment other (chart.inside other member)) := by
    by_cases inhabited : Nonempty (payload.denote base)
    · let armChart :=
        chart.arm op.payloadScalar representation
          (fun point => op.payloadScalar.domain (function point 0))
          (pap_preimage_c_analytic representation op.classify_fibres.1) (fun _ _ takes => takes)
          (Dual.Admissibility.armRight chart.lift (Phrase.unary op operand) (Pure.left pure)
            inhabited)
          (fun point member takes => by
            simp only [Dual.Admissibility.armRight]
            rw [takesRight point member takes]
            rfl)
      exact (rightAdmissible armChart (Pure.right (Pure.right pure))).mono
        fun _ holds member takes =>
          let ⟨radius, positive, inside⟩ := holds ⟨member, takes⟩
          ⟨radius, positive, fun other near =>
            let ⟨⟨otherMember, otherTakes⟩, admits⟩ := inside other near
            ⟨otherMember, otherTakes, fun _ _ => admits⟩⟩
    · exact Measure.ae_of_forall fun _ _ takes => absurd ⟨op.payloadScalar.ofReal _ takes⟩ inhabited
  have leftAdmits : (volumePi outer.length).AE fun point =>
    chart.part point →
      ¬op.payloadScalar.domain (function point 0) →
      ∃ radius,
        lt zero radius ∧
          ∀ other,
            ball point radius other →
              ∃ member : chart.part other,
                ¬op.payloadScalar.domain (function other 0) ∧
                  ∀ value,
                    (Phrase.unary op operand).eval base (Pure.left pure)
                          (chart.lift (chart.top.environment other (chart.inside other member))) =
                        Sum.inl value →
                      Dual.Admissibility.AdmissibleVia .two
                        (Dual.Admissibility.armLeft chart.lift (Phrase.unary op operand)
                          (Pure.left pure) ⟨value⟩)
                        left (Pure.left (Pure.right pure))
                        (chart.top.environment other (chart.inside other member)) := by
    obtain ⟨zeroRepresentation⟩ := chart.constant (fun _ => zero : carrier 1)
    let armChart :=
      chart.arm Scalar.unit zeroRepresentation
        (fun point => ¬op.payloadScalar.domain (function point 0))
        (pap_preimage_c_analytic representation op.classify_fibres.2) (fun _ _ _ => rfl)
        (Dual.Admissibility.armLeft chart.lift (Phrase.unary op operand) (Pure.left pure) ⟨()⟩)
        (fun point member fails => by
          simp only [Dual.Admissibility.armLeft]
          rw [takesLeft point member fails]
          rfl)
    exact (leftAdmissible armChart (Pure.left (Pure.right pure))).mono fun _ holds member fails =>
      let ⟨radius, positive, inside⟩ := holds ⟨member, fails⟩
      ⟨radius, positive, fun other near =>
        let ⟨⟨otherMember, otherFails⟩, admits⟩ := inside other near
        ⟨otherMember, otherFails, fun _ _ => admits⟩⟩
  refine (((UnaryOp.classifier_admissible_ae op moves operand operandFragment chart (Pure.left pure)
          (operandAdmissible operandFragment chart operandPure)).and
        rightAdmits).and
      leftAdmits).mono
    fun point holds member => ?_
  by_cases takes : op.payloadScalar.domain (function point 0)
  · obtain ⟨radius, positive, both⟩ := ball_min (holds.1.1 member) (holds.1.2 member takes)
    refine ⟨radius, positive, fun other near => ?_⟩
    obtain ⟨⟨otherMember, scrutineeAdmits⟩, ⟨_, otherTakes, armAdmits⟩⟩ := both other near
    exact ⟨otherMember, scrutineeAdmits,
      fun _ taken =>
        (Bool.false_ne_true
          (congrArg Sum.isLeft ((takesRight other otherMember otherTakes).symm.trans taken))).elim,
      armAdmits⟩
  · obtain ⟨radius, positive, both⟩ := ball_min (holds.1.1 member) (holds.2 member takes)
    refine ⟨radius, positive, fun other near => ?_⟩
    obtain ⟨⟨otherMember, scrutineeAdmits⟩, ⟨_, otherFails, armAdmits⟩⟩ := both other near
    exact ⟨otherMember, scrutineeAdmits, armAdmits,
      fun _ taken =>
        (Bool.false_ne_true
          (congrArg Sum.isLeft (taken.symm.trans (takesLeft other otherMember otherFails)))).elim⟩

private theorem admissible_fragment {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    AdmissibleFragment phrase ∧ phrase.AtOperand AdmissibleFragment := by
  refine Phrase.walk
    (motive := fun _ _ phrase => AdmissibleFragment phrase ∧ phrase.AtOperand AdmissibleFragment) ?_
    phrase
  exact { var := fun _ => by
            exact ⟨fun _ _ chart pure => trivially _ pure chart fun _ => True.intro, trivial⟩
          unit := by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          atomEq := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          indexEq := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          indexArith := fun _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          literal := fun _ _ => by
            exact ⟨fun _ _ chart pure => trivially _ pure chart fun _ => True.intro, trivial⟩
          pair := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          projectFirst := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          projectSecond := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          inl := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          inr := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          valueSumCases := fun scrutinee left right scrutineeAdmissible leftAdmissible rightAdmissible => by
            refine ⟨?_, trivial⟩
            intro fragment
            cases scrutinee with
            | unary op operand =>
                obtain ⟨moves, operandFragment, leftFragment, rightFragment⟩ := fragment
                cases op <;>
                  exact value_cases_ae _ moves operand left right operandFragment
                    scrutineeAdmissible.2 (leftAdmissible.1 leftFragment)
                    (rightAdmissible.1 rightFragment)
            | _ => exact False.elim fragment
          lam := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          app := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          ite := fun condition left right conditionAdmissible leftAdmissible rightAdmissible => by
            refine ⟨?_, trivial⟩
            intro fragment _ chart pure
            refine (((conditionAdmissible.1 fragment.1 chart (Pure.left pure)).and
                  (leftAdmissible.1 fragment.2.1 chart (Pure.left (Pure.right pure)))).and
                (rightAdmissible.1 fragment.2.2 chart (Pure.right (Pure.right pure)))).mono
              fun _ holds member => ?_
            exact ((holds.1.1 member).and ((holds.1.2 member).and (holds.2 member))).mono
              fun _ admits => ⟨admits.1, fun _ => admits.2.1, fun _ => admits.2.2⟩
          nullary := fun _ => by
            exact ⟨fun _ _ chart pure => trivially _ pure chart fun _ => True.intro, trivial⟩
          unary := fun op operand operandAdmissible => by
            refine ⟨?_, operandAdmissible.1⟩
            intro fragment _ chart pure
            exact UnaryOp.admissible_ae op operand fragment chart pure
              (operandAdmissible.1 fragment.operand chart pure)
          binary := fun op left right leftAdmissible rightAdmissible => by
            refine ⟨?_, trivial⟩
            intro fragment _ chart pure
            exact BinaryOp.admissible_ae op left right fragment chart pure
              (leftAdmissible.1 fragment.binary_parts.1 chart (Pure.left pure))
              (rightAdmissible.1 fragment.binary_parts.2 chart (Pure.right pure))
          reduce := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          tabulate := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          tensorIndex := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          dotGeneral := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          scatterAdd := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          roll := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          unroll := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          fold := fun _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          argsNil := by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          argsCons := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          ret := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          prim := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          lift := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          bind := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          score := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          sumCases := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          superpose := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          mem := fun _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          memRec := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          vmap := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          thunk := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          force := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          promote := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          fail := by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          fix := fun _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          rankFix := fun _ _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          foldM := fun _ _ _ _ _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment
          normalizeTotal := fun _ _ => by
            refine ⟨?_, trivial⟩
            intro fragment
            first
              | exact True.intro
              | exact False.elim fragment }

/-- A fragment value is admissible on a ball around almost every point of its
context's domain. -/
@[trust_claim] theorem admissible_ae {ty : Ty} (value : context ⊢ ty)
    (fragment : value.ADEVCompatible) (scalars : ScalarContext context) (pure : Pure value) :
    (volumePi context.length).AE fun point =>
      scalars.domain point → scalars.OnBall (Dual.Admissibility.Admissible .two value pure) point :=
  ((admissible_fragment value).1 fragment (Chart.self scalars) pure).mono fun _ holds member =>
    let ⟨radius, positive, inside⟩ := holds member
    ⟨radius, positive, fun other _ near =>
      let ⟨_, admits⟩ := inside other near
      admits⟩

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
    (representation : PAPRepresentation scalars.domain function) {point : carrier context.length}
    (member : scalars.domain point)
    (regular : (∃ radius,
        lt zero radius ∧ ∀ other, ball point radius other → scalars.domain other) ∧
      ∀ input output,
        HasDerivative (coordinateSliceAt (fun other => function other output) point input) zero
          (representation.intensionalDerivative point input output))
    (input : Fin context.length) (fixed : scalars.Fixed (axis input)) :
    ∃ curve : selection.Carrier → Env base context,
      curve zero = scalars.environment point member ∧
        Dual.Relation.EnvRelated .two context curve
          (scalars.dual (scalars.environment point member) (axis input)) ∧
        NearZero (fun step =>
          ∃ inside,
            curve step =
              scalars.environment (ScalarContext.lineVector point (axis input) step) inside) ∧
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
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.value_tangent_ae
    (scalars : ScalarContext context) (value : context ⊢ ℝ) (fragment : value.ADEVCompatible)
    (pure : Pure value) {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    (agrees : ∀ point member,
      function point = linePoint (value.eval base pure (scalars.environment point member)).val) :
    (volumePi context.length).AE fun point =>
      ∀ member : scalars.domain point,
        ∀ input,
          scalars.Fixed (axis input) →
            (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure)
                (scalars.dual (scalars.environment point member) (axis input)) =
              (value.eval base pure (scalars.environment point member),
                Carrier.Stock.Real.realLift
                  (representation.intensionalDerivative point input 0)) := by
  refine ((representation.intensionalDerivative_ae (volumePi_null_analytic_zeros _)).and
      (admissible_ae value fragment scalars pure)).mono
    fun point holds member input fixed => ?_
  obtain ⟨curve, start, related, near, slope⟩ :=
    along_axis scalars representation member (holds.1 member) input fixed
  obtain ⟨_, admitsPositive, admits⟩ := holds.2 member
  have admissible : Dual.Admissibility.Admissible .two value pure (curve zero) := by
    rw [start]
    exact admits point member (ball_center point admitsPositive)
  have valueRelated := Dual.dualValue_related value pure related admissible
  have primal : (value.eval base pure (curve zero)).val = _ := valueRelated.1
  rw [start] at primal
  refine Prod.ext (Subtype.ext primal.symm)
    (Subtype.ext ((hasDerivativeOn_two_iff.mp valueRelated.2).unique ?_))
  refine slope.congr_near_zero (near.mono fun step ⟨lies, equal⟩ => ?_)
  show function _ 0 = (value.eval base pure (curve step)).val
  rw [agrees _ lies, equal]
  rfl

/-! ### Code -/

/-- A return's generated program at the coordinate dual of almost every point
is surely the value and its intensional derivative, at the unit weight. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.ret_tangent_ae
    (scalars : ScalarContext context) (value : context ⊢ ℝ) (fragment : value.ADEVCompatible)
    (pure : Pure value) {environment : FirstOrderContext context}
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    (agrees : ∀ point member,
      function point = linePoint (value.eval base pure (scalars.environment point member)).val) :
    (volumePi context.length).AE fun point =>
      ∀ member : scalars.domain point,
        ∀ input,
          scalars.Fixed (axis input) →
            ((Code.Generated.ret (environment := environment) (result := .real .all) value
                  pure).interpretation).kernel
                (scalars.dual (scalars.environment point member) (axis input)) =
              Measure.dirac (FirstOrder.space (.product Code.jetFirstOrder Code.jetFirstOrder))
                ((value.eval base pure (scalars.environment point member),
                    Carrier.Stock.Real.realLift
                      (representation.intensionalDerivative point input 0)),
                  Code.unitJetValue) :=
  (value.value_tangent_ae scalars fragment pure representation agrees).mono
    fun _ holds member input fixed =>
      (Code.Generated.ret_kernel value pure _).trans
        (congrArg (fun jet => Measure.dirac _ (jet, Code.unitJetValue)) (holds member input fixed))

/-- A bind of a returned fragment value into a returned fragment body generates,
through `bindReturnFill`, the program of the body with the value substituted,
which stays in the fragment. At the coordinate dual of almost every point that
program is surely the substituted body's value and its intensional derivative,
at the unit weight. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.bind_tangent_ae
    (scalars : ScalarContext context) {first : Ty} (value : context ⊢ first)
    (body : (context, first) ⊢ ℝ) (valueFragment : value.ADEVCompatible)
    (bodyFragment : body.ADEVCompatible) (pure : Pure (body.subst (Substitution.single value)))
    {environment : FirstOrderContext context}
    {function : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain function)
    (agrees : ∀ point member,
      function point =
        linePoint ((body.subst (Substitution.single value)).eval base pure
          (scalars.environment point member)).val) :
    (volumePi context.length).AE fun point =>
      ∀ member : scalars.domain point,
        ∀ input,
          scalars.Fixed (axis input) →
            ((Code.Generated.ret (environment := environment) (result := .real .all)
                  (body.subst (Substitution.single value)) pure).interpretation).kernel
                (scalars.dual (scalars.environment point member) (axis input)) =
              Measure.dirac (FirstOrder.space (.product Code.jetFirstOrder Code.jetFirstOrder))
                (((body.subst (Substitution.single value)).eval base pure
                      (scalars.environment point member),
                    Carrier.Stock.Real.realLift
                      (representation.intensionalDerivative point input 0)),
                  Code.unitJetValue) :=
  (body.subst (Substitution.single value)).ret_tangent_ae scalars (Phrase.NumericFragmentWith.subst
      body bodyFragment (Substitution.single value) fun boundVar => by
        cases boundVar with
        | head => exact valueFragment
        | tail => trivial) pure representation agrees

/-- A unary row's generated program at the coordinate dual of almost every
point is surely the row's value and its intensional derivative, at the unit
weight. The exponential and every other real row are unary rows in the
fragment, and their generated program is the return of the row. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.unary_tangent_ae
    (scalars : ScalarContext context) {argumentTy : Ty} (op : UnaryOp argumentTy (ty% ℝ))
    (argument : context ⊢ argumentTy) (fragment : (Phrase.unary op argument).ADEVCompatible)
    (pure : Pure (Phrase.unary op argument)) {environment : FirstOrderContext context}
    {call : carrier context.length → carrier 1}
    (representation : PAPRepresentation scalars.domain call)
    (agrees : ∀ point member,
      call point =
        linePoint
          ((Phrase.unary op argument).eval base pure (scalars.environment point member)).val) :
    (volumePi context.length).AE fun point =>
      ∀ member : scalars.domain point,
        ∀ input,
          scalars.Fixed (axis input) →
            ((Code.Generated.unary (environment := environment) op argument
                  pure).interpretation).kernel
                (scalars.dual (scalars.environment point member) (axis input)) =
              Measure.dirac (FirstOrder.space (.product Code.jetFirstOrder Code.jetFirstOrder))
                (((Phrase.unary op argument).eval base pure (scalars.environment point member),
                    Carrier.Stock.Real.realLift
                      (representation.intensionalDerivative point input 0)),
                  Code.unitJetValue) :=
  (Phrase.unary op argument).ret_tangent_ae scalars fragment pure representation agrees

end RePPL.Inference.ADEV.PAP
