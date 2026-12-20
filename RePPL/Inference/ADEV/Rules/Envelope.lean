module

public import RePPL.Inference.ADEV.Rules
public import Probability.Measure.Integral.Bounded
meta import Trust.Claim

@[expose] public section

/-! Local envelopes of a real reading, and the domination they give a draw site.

The uniform rule asks, along every related curve, for one integrable function of
the draw that bounds every difference quotient of the loss on a punctured
neighborhood of zero. The neighborhood is chosen before the draw, so a bound
that holds draw by draw on neighborhoods that shrink with the draw is not
enough.

The neighborhood comes from the moving coordinates alone. A related curve moves
a real coordinate with value `x₀` and tangent `d` by at most `|d| + 1` per unit
step near zero, and so stays within `|x₀| + |d| + 1` on steps below one
(`Moves`). It holds a unit-interval coordinate fixed. `Controlled` collects
those facts for every coordinate of an environment at one step, and
`EnvRelated.controlled` proves them near zero for every related curve.

A reading is `Enclosed` by three bounds: `size` bounds it at every input,
which is what the global family `IntegralFamily.certified` asks; and at a step
where the curve is controlled, `value` bounds the reading and `slope` its
increment per unit step, read at the dual input. Sums add the bounds, and
products take `value_f·value_g` and `value_f·slope_g + value_g·slope_f`. Every
bound here is constant in the draw, so a product of two needs no
integrability certificate.

`SiteEnvelope` is the bound at a draw site: the reading takes a draw as well as
an input, and the neighborhood is uniform in the draw. `SiteEnvelope.dominated`
turns it into the uniform rule's premise: the family's integral at every
parameter is certified by the size bound, and the slope bound is the
dominator, a constant integrable under any probability law of the draw. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Rules.Envelope

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base

variable {side : Side}

/-! ### Scalars -/

/-- The real a numeric value names: a real itself, a nonnegative or positive
real through its embedding, and a unit-interval point as its real. Other types
name zero. -/
def scalarOf : (ty : Ty) → ty.denote base → selection.Carrier
  | .real _, value => value.val
  | _, _ => zero

/-- The real value and tangent the dual of a real carries: its primal's value
and its tangent when the real moves, and zero when it is held fixed. -/
def dualRealScalar (domain : Domain) :
    (primal : Option Domain) →
      (Dual.Core.dualReal domain primal).denote base →
      selection.Carrier × selection.Carrier
  | some _, dual => (dual.1.val, dual.2.val)
  | none, _ => (zero, zero)

/-- The real value and tangent a dual of a moving numeric type carries. -/
def dualScalar :
    (ty : Ty) → (Dual.Core.dualTy ty).denote base → selection.Carrier × selection.Carrier
  | .real domain, dual => dualRealScalar domain domain.dualPrimal dual
  | _, _ => (zero, zero)

/-! ### Controlled curves -/

/-- At a step, a real curve stays within its dual value's size plus its
tangent's size plus one, and its increment is at most the step's size times its
tangent's size plus one. -/
def Moves (curve : selection.Carrier → selection.Carrier)
    (dual : selection.Carrier × selection.Carrier) (step : selection.Carrier) : Prop :=
  le (abs (curve step)) (add (abs dual.1) (add (abs dual.2) one)) ∧
    le (abs (sub (curve step) (curve zero))) (mul (abs step) (add (abs dual.2) one))

/-- A curve with value `dual.1` and derivative `dual.2` at zero moves as
`Moves` says on the steps near zero. -/
@[trust_claim] theorem moves_near {curve : selection.Carrier → selection.Carrier}
    {dual : selection.Carrier × selection.Carrier} (start : curve zero = dual.1)
    (moving : HasDerivativeOn side curve zero dual.2) : NearZeroOn side (Moves curve dual) := by
  classical
  obtain ⟨radius, radiusPositive, close⟩ := moving one one_positive
  have unitNear : NearZero fun displacement : selection.Carrier => lt (abs displacement) one :=
    ⟨one, one_positive, fun _ small => small⟩
  have closeNear : NearZero fun displacement : selection.Carrier => displacement ≠ zero →
      lt (abs (sub (secant curve zero (side.along displacement)) dual.2)) one :=
    ⟨radius, radiusPositive, fun displacement small nonzero => close displacement nonzero small⟩
  have slopeNonnegative : le zero (add (abs dual.2) one) := by
    have size := abs_nonnegative dual.2
    have unit := le_of_lt one_positive
    real_grind
  show NearZero fun displacement => Moves curve dual (side.along displacement)
  refine NearZero.mono (unitNear.and closeNear) fun displacement holds => ?_
  obtain ⟨unitSmall, secantClose⟩ := holds
  by_cases vanished : displacement = zero
  · subst vanished
    rw [side.along_zero]
    refine ⟨?_, ?_⟩
    · have size := abs_nonnegative dual.2
      have unit := le_of_lt one_positive
      rw [start]
      real_grind
    · rw [sub_self, abs_zero, zero_mul]
      exact le_refl zero
  · have stepNonzero := side.along_nonzero vanished
    have stepSize := side.abs_along displacement
    have near := secantClose vanished
    generalize side.along displacement = step at stepNonzero stepSize near ⊢
    have secantBound : le (abs (secant curve zero step)) (add (abs dual.2) one) := by
      have triangle := abs_add_le (sub (secant curve zero step) dual.2) dual.2
      rw [show add (sub (secant curve zero step) dual.2) dual.2 = secant curve zero step by
        real_grind] at triangle
      have strict := le_of_lt near
      real_grind
    have increment : sub (curve step) (curve zero) = mul (secant curve zero step) step := by
      unfold secant
      rw [zero_add, div_mul_cancel _ stepNonzero]
    have slopePart : le (abs (sub (curve step) (curve zero)))
        (mul (abs step) (add (abs dual.2) one)) := by
      rw [increment, abs_mul, mul_comm (abs (secant curve zero step))]
      exact mul_le_mul_nonnegative_left secantBound (abs_nonnegative step)
    refine ⟨?_, slopePart⟩
    have triangle := abs_add_le (sub (curve step) (curve zero)) (curve zero)
    rw [show add (sub (curve step) (curve zero)) (curve zero) = curve step by real_grind]
      at triangle
    have stepBelow : le (abs step) one := by
      rw [stepSize]
      exact le_of_lt unitSmall
    have shrunk := mul_le_mul_nonnegative_right stepBelow slopeNonnegative
    real_grind

/-- At a step, a coordinate of a curve moves within what its dual reads: a real,
nonnegative or positive coordinate as `Moves` says, and a unit-interval
coordinate not at all. Other coordinates are not read. -/
def ControlsReal (domain : Domain) :
    (primal : Option Domain) →
      (selection.Carrier → (Ty.real domain).denote base) →
      (Dual.Core.dualReal domain primal).denote base →
      selection.Carrier →
      Prop
  | some primal, curve, dual, step =>
      Moves (fun moment => scalarOf (.real domain) (curve moment))
        (dualRealScalar domain (some primal) dual) step
  | none, curve, _, step => curve step = curve zero

/-- At a step, a coordinate of a curve moves within what its dual reads: a
moving real coordinate as `Moves` says, and a fixed one not at all. Other
coordinates are not read. -/
def Controls :
    (ty : Ty) →
      (selection.Carrier → ty.denote base) →
      (Dual.Core.dualTy ty).denote base →
      selection.Carrier →
      Prop
  | .real domain, curve, dual, step => ControlsReal domain domain.dualPrimal curve dual step
  | .unit, _, _, _ => True
  | .bool, _, _, _ => True
  | .atom, _, _, _ => True
  | .nat, _, _, _ => True
  | .index _, _, _, _ => True
  | .product _ _, _, _, _ => True
  | .sum _ _, _, _, _ => True
  | .arrow _ _, _, _, _ => True
  | .tensor _ _, _, _, _ => True
  | .thunk _ _, _, _, _ => True
  | .data _ _ _, _, _, _ => True

theorem ControlsReal.moves {domain primal : Domain} :
    {option : Option Domain} →
      option = some primal →
      {curve : selection.Carrier → (Ty.real domain).denote base} →
      {dual : (Dual.Core.dualReal domain option).denote base} →
      {step : selection.Carrier} →
      ControlsReal domain option curve dual step →
      Moves (fun moment => scalarOf (.real domain) (curve moment))
        (dualRealScalar domain option dual) step
  | _, rfl, _, _, _, controls => controls

/-- A related real coordinate is controlled near zero. -/
@[trust_claim] theorem ControlsReal.near (domain : Domain) :
    (primal : Option Domain) →
      {curve : selection.Carrier → (Ty.real domain).denote base} →
      {dual : (Dual.Core.dualReal domain primal).denote base} →
      Dual.Relation.RelatedReal side domain primal curve dual →
      NearZeroOn side (ControlsReal domain primal curve dual)
  | some _, curve, dual, related =>
      moves_near (curve := fun moment => (curve moment).val) (dual := (dual.1.val, dual.2.val))
        related.1 related.2
  | none, _, _, related => related.1

/-- A related coordinate is controlled near zero. -/
@[trust_claim] theorem Controls.near :
    (ty : Ty) →
      {curve : selection.Carrier → ty.denote base} →
      {dual : (Dual.Core.dualTy ty).denote base} →
      Dual.Relation.Related side ty curve dual →
      NearZeroOn side (Controls ty curve dual)
  | .real domain, _, _, related => ControlsReal.near domain domain.dualPrimal related
  | .unit, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .bool, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .atom, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .nat, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .index _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .product _ _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .sum _ _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .arrow _ _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .tensor _ _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .thunk _ _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | .data _ _ _, _, _, _ => NearZeroOn.of_forall fun _ => True.intro

/-- Every coordinate of an environment's curve is controlled at a step. -/
def Controlled :
    (context : Ctx) →
      (selection.Carrier → Env base context) →
      Env base (Dual.Core.dualCtx context) →
      selection.Carrier →
      Prop
  | [], _, _, _ => True
  | ty :: rest, curve, dual, step =>
      Controls ty (fun moment => (curve moment).1) dual.1 step ∧
        Controlled rest (fun moment => (curve moment).2) dual.2 step

/-- A controlled environment controls each of its variables. -/
theorem Controlled.get :
    {context : Ctx} →
      {ty : Ty} →
      (boundVar : Var context ty) →
      {curve : selection.Carrier → Env base context} →
      {dual : Env base (Dual.Core.dualCtx context)} →
      {step : selection.Carrier} →
      Controlled context curve dual step →
      Controls ty (fun moment => boundVar.get base (curve moment))
        ((Dual.Core.dualVar boundVar).get base dual) step
  | _ :: _, _, .head, _, _, _, controlled => controlled.1
  | _ :: _, _, .tail boundVar, _, _, _, controlled => Controlled.get boundVar controlled.2

/-- A related curve is controlled near zero, at one neighborhood for every
coordinate. -/
@[trust_claim] theorem _root_.RePPL.Inference.ADEV.Dual.Relation.EnvRelated.controlled :
    {context : Ctx} →
      {curve : selection.Carrier → Env base context} →
      {dual : Env base (Dual.Core.dualCtx context)} →
      Dual.Relation.EnvRelated side context curve dual →
      NearZeroOn side (Controlled context curve dual)
  | [], _, _, _ => NearZeroOn.of_forall fun _ => True.intro
  | ty :: _, _, _, related =>
      (Controls.near ty related.1).and (Dual.Relation.EnvRelated.controlled related.2)

/-! ### Enclosed readings -/

/-- A real reading of environments is enclosed by three bounds. `size` bounds
it at every input. At a step where a curve is controlled, and controlled at
zero, `value` bounds the reading and `slope` bounds its increment per unit
step, both read at the curve's dual input. -/
def Enclosed (context : Ctx) (reading : Env base context → selection.Carrier)
    (size : Env base context → selection.Carrier)
    (value slope : Env base (Dual.Core.dualCtx context) → selection.Carrier) : Prop :=
  (∀ input, le (abs (reading input)) (size input)) ∧
    ∀ curve dual step,
      Controlled context curve dual step →
        Controlled context curve dual zero →
        le (abs (reading (curve step))) (value dual) ∧
          le (abs (sub (reading (curve step)) (reading (curve zero)))) (mul (abs step) (slope dual))

namespace Enclosed

variable {context : Ctx} {reading other : Env base context → selection.Carrier}
  {size otherSize : Env base context → selection.Carrier}
  {value slope otherValue otherSlope : Env base (Dual.Core.dualCtx context) → selection.Carrier}

/-- Bounds on a reading bound every reading equal to it. -/
theorem congr (enclosed : Enclosed context reading size value slope)
    (equal : ∀ input, other input = reading input) : Enclosed context other size value slope := by
  have same : other = reading := funext equal
  subst same
  exact enclosed

/-- A constant is enclosed by any bound on its size, with any nonnegative
slope. -/
theorem constant (scalar bound slopeBound : selection.Carrier) (bounded : le (abs scalar) bound)
    (slopeNonnegative : le zero slopeBound) :
    Enclosed context (fun _ => scalar) (fun _ => bound) (fun _ => bound) (fun _ => slopeBound) := by
  refine ⟨fun _ => bounded, fun _ _ step _ _ => ⟨bounded, ?_⟩⟩
  show le (abs (sub scalar scalar)) (mul (abs step) slopeBound)
  rw [sub_self, abs_zero]
  exact mul_nonnegative (abs_nonnegative step) slopeNonnegative

/-- A reading whose curves move as `Moves` says is enclosed by its size, its
dual value's size plus its tangent's size plus one, and its tangent's size plus
one. -/
theorem ofMoves
    (dual : Env base (Dual.Core.dualCtx context) → selection.Carrier × selection.Carrier)
    (moves : ∀ curve dualInput step,
      Controlled context curve dualInput step →
        Moves (fun moment => reading (curve moment)) (dual dualInput) step) :
    Enclosed context reading (fun input => abs (reading input))
      (fun dualInput => add (abs (dual dualInput).1) (add (abs (dual dualInput).2) one))
      (fun dualInput => add (abs (dual dualInput).2) one) :=
  ⟨fun _ => le_refl _,
    fun curve dualInput step controlled _ => moves curve dualInput step controlled⟩

/-- A reading in `[-1, 1]` that holds still on controlled curves is enclosed by
one, with slope zero. -/
theorem ofFixed (unit : ∀ input, le (abs (reading input)) one)
    (fixed : ∀ curve dualInput step,
      Controlled context curve dualInput step → reading (curve step) = reading (curve zero)) :
    Enclosed context reading (fun _ => one) (fun _ => one) (fun _ => zero) := by
  refine ⟨unit, fun curve dualInput step controlled _ => ⟨unit _, ?_⟩⟩
  show le (abs (sub (reading (curve step)) (reading (curve zero)))) (mul (abs step) zero)
  rw [fixed curve dualInput step controlled, sub_self, abs_zero, mul_zero]
  exact le_refl zero

/-- Negation keeps the bounds. -/
theorem negation (enclosed : Enclosed context reading size value slope) :
    Enclosed context (fun input => neg (reading input)) size value slope := by
  refine ⟨fun input => ?_, fun curve dual step controlled controlledZero => ?_⟩
  · show le (abs (neg (reading input))) (size input)
    rw [abs_neg]
    exact enclosed.1 input
  · obtain ⟨bounded, increment⟩ := enclosed.2 curve dual step controlled controlledZero
    refine ⟨?_, ?_⟩
    · show le (abs (neg (reading (curve step)))) (value dual)
      rw [abs_neg]
      exact bounded
    · show le (abs (sub (neg (reading (curve step))) (neg (reading (curve zero)))))
        (mul (abs step) (slope dual))
      rw [show sub (neg (reading (curve step))) (neg (reading (curve zero))) =
          neg (sub (reading (curve step)) (reading (curve zero))) by real_grind,
        abs_neg]
      exact increment

/-- A sum is enclosed by the sums of the bounds. -/
theorem sum (left : Enclosed context reading size value slope)
    (right : Enclosed context other otherSize otherValue otherSlope) :
    Enclosed context (fun input => add (reading input) (other input))
      (fun input => add (size input) (otherSize input))
      (fun dual => add (value dual) (otherValue dual))
      (fun dual => add (slope dual) (otherSlope dual)) := by
  refine ⟨fun input => ?_, fun curve dual step controlled controlledZero => ?_⟩
  · have triangle := abs_add_le (reading input) (other input)
    have first := left.1 input
    have second := right.1 input
    show le (abs (add (reading input) (other input))) (add (size input) (otherSize input))
    real_grind
  · obtain ⟨leftBounded, leftIncrement⟩ := left.2 curve dual step controlled controlledZero
    obtain ⟨rightBounded, rightIncrement⟩ := right.2 curve dual step controlled controlledZero
    refine ⟨?_, ?_⟩
    · have triangle := abs_add_le (reading (curve step)) (other (curve step))
      show le (abs (add (reading (curve step)) (other (curve step))))
        (add (value dual) (otherValue dual))
      real_grind
    · have triangle := abs_add_le (sub (reading (curve step)) (reading (curve zero)))
        (sub (other (curve step)) (other (curve zero)))
      rw [show add (sub (reading (curve step)) (reading (curve zero)))
            (sub (other (curve step)) (other (curve zero))) =
          sub (add (reading (curve step)) (other (curve step)))
            (add (reading (curve zero)) (other (curve zero))) by real_grind] at triangle
      show le
        (abs (sub (add (reading (curve step)) (other (curve step)))
          (add (reading (curve zero)) (other (curve zero)))))
        (mul (abs step) (add (slope dual) (otherSlope dual)))
      real_grind

/-- A difference is enclosed by the sums of the bounds. -/
theorem difference (left : Enclosed context reading size value slope)
    (right : Enclosed context other otherSize otherValue otherSlope) :
    Enclosed context (fun input => sub (reading input) (other input))
      (fun input => add (size input) (otherSize input))
      (fun dual => add (value dual) (otherValue dual))
      (fun dual => add (slope dual) (otherSlope dual)) :=
  (left.sum right.negation).congr fun _ => by real_grind

/-- A product is enclosed by the product of the sizes and of the values, and by
the product rule's slope `value·slope' + value'·slope`. -/
theorem product (left : Enclosed context reading size value slope)
    (right : Enclosed context other otherSize otherValue otherSlope) :
    Enclosed context (fun input => mul (reading input) (other input))
      (fun input => mul (size input) (otherSize input))
      (fun dual => mul (value dual) (otherValue dual)) (fun dual =>
        add (mul (value dual) (otherSlope dual)) (mul (otherValue dual) (slope dual))) := by
  refine ⟨fun input => abs_mul_le_of_le (left.1 input) (right.1 input),
    fun curve dual step controlled controlledZero => ?_⟩
  obtain ⟨leftBounded, leftIncrement⟩ := left.2 curve dual step controlled controlledZero
  obtain ⟨rightBounded, rightIncrement⟩ := right.2 curve dual step controlled controlledZero
  have otherStart := (right.2 curve dual zero controlledZero controlledZero).1
  refine ⟨abs_mul_le_of_le leftBounded rightBounded, ?_⟩
  -- f(t)g(t) - f(0)g(0) = f(t)·(g(t) - g(0)) + g(0)·(f(t) - f(0))
  have split : sub (mul (reading (curve step)) (other (curve step)))
        (mul (reading (curve zero)) (other (curve zero))) =
      add (mul (reading (curve step)) (sub (other (curve step)) (other (curve zero))))
        (mul (other (curve zero)) (sub (reading (curve step)) (reading (curve zero)))) := by
    real_grind
  have first := abs_mul_le_of_le leftBounded rightIncrement
  have second := abs_mul_le_of_le otherStart leftIncrement
  have triangle := abs_add_le
    (mul (reading (curve step)) (sub (other (curve step)) (other (curve zero))))
    (mul (other (curve zero)) (sub (reading (curve step)) (reading (curve zero))))
  rw [← split] at triangle
  show le
    (abs (sub (mul (reading (curve step)) (other (curve step)))
      (mul (reading (curve zero)) (other (curve zero)))))
    (mul (abs step) (add (mul (value dual) (otherSlope dual)) (mul (otherValue dual) (slope dual))))
  real_grind

end Enclosed

/-! ### Draw sites -/

/-- Bounds on a reading at a draw site, uniform in the draw. `size` bounds the
reading at every input and draw. Along a related curve there is one
neighborhood of zero, chosen before the draw, on which `value` bounds the
reading and `slope` bounds its increment per unit step at every draw. -/
structure SiteEnvelope (side : Side) (context : Ctx) {Ω : Type}
    (reading : Env base context → Ω → selection.Carrier)
    (size : Env base context → selection.Carrier)
    (value slope : Env base (Dual.Core.dualCtx context) → selection.Carrier) : Prop where
  size_le : ∀ input draw, le (abs (reading input draw)) (size input)
  slope_nonnegative : ∀ dualInput, le zero (slope dualInput)
  near : ∀ curve dualInput, Dual.Relation.EnvRelated side context curve dualInput →
    NearZeroOn side fun step => ∀ draw,
      le (abs (reading (curve step) draw)) (value dualInput) ∧
        le (abs (sub (reading (curve step) draw) (reading (curve zero) draw)))
          (mul (abs step) (slope dualInput))

/-- A site envelope dominates the reading's difference quotients under any
probability law of the draw: the size bound certifies the integral at every
parameter, and the slope bound, constant in the draw, is the dominator. This
is the uniform rule's premise. -/
@[trust_claim] theorem SiteEnvelope.dominated {context : Ctx} {α : Type} {space : Space α}
    {draws : Measure space} (probability : draws.IsProbability)
    {reading : Env base context → α → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {value slope : Env base (Dual.Core.dualCtx context) → selection.Carrier}
    (measurable : ∀ input, MeasurableMap space borel (reading input))
    (envelope : SiteEnvelope side context reading size value slope)
    (domain : Env base context → Prop) :
    AlongRelated (side := side) context domain fun curve _ =>
      ∃ family : IntegralFamily draws,
        (∀ step draw, family.integrand step draw = reading (curve step) draw) ∧
          HasDominatedDifferenceQuotients family zero side := by
  intro curve dualInput related _
  have slice : ∀ input, ∃ integral, HasRealIntegral draws (reading input) integral := fun input =>
    hasRealIntegral_of_bounded probability (measurable input)
      (fun draw => (abs_le.mp (envelope.size_le input draw)).1)
      (fun draw => (abs_le.mp (envelope.size_le input draw)).2)
  refine ⟨⟨fun step draw => reading (curve step) draw,
      fun step => Classical.choose (slice (curve step)),
      fun step => Classical.choose_spec (slice (curve step))⟩,
    fun _ _ => rfl, ?_⟩
  obtain ⟨radius, radiusPositive, near⟩ := envelope.near curve dualInput related
  refine ⟨radius, fun _ => slope dualInput, slope dualInput, radiusPositive,
    HasRealIntegral.const probability _, fun _ => envelope.slope_nonnegative dualInput, ?_⟩
  intro displacement nonzero small draw
  have increment := (near displacement small draw).2
  exact secant_le_of_increment (curve := fun step => reading (curve step) draw)
    (side.along_nonzero nonzero) increment

end RePPL.Inference.ADEV.Rules.Envelope
