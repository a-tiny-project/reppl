module
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Distributions.Normal
public import RePPL.Distributions.Normal.Density
public import RePPL.Distributions.Normal.LogDensity
public import RePPL.Inference.ADEV.Rules.Integrability
public import Probability.Analysis.Gaussian.SecondMoment
public import Probability.Real.Grind.Basic
meta import Trust.Claim

@[expose] public section

/-! Quadratic losses at a Gaussian call.

`gaussianCall` leaves its interchange premise open for every loss but the
identity, and the bind rule leaves `BindIntegrable` open at every bind. Both
close with no limit argument when the loss, read at the affine draw
`mean + sqrt(variance) * ε`, is a quadratic in the standard draw `ε` at every
step of the curve. The premise is algebraic: it names no derivative.

The standard Normal's first two moments are `0` and `1`, so it integrates a
quadratic `q` to the two-point rule `(q(1) + q(-1)) / 2` (`Quadratic.integral`).
A quadratic is fixed by its readings at `0`, `1` and `-1`
(`Quadratic.expand`), so a reading that is a quadratic in the draw at every step
moves as one: its tangent at each draw is the quadratic of the tangents at those
three draws (`Quadratic.tangent`), and the two-point rule moves at the tangents'
two-point rule (`hermiteMean_hasDerivative`). The pointwise tangent is the
loss's own relation at the draw's reparameterized jet, which `affine_related`
supplies.

`quadratic_interchange` is the interchange premise from the quadratic, and
`BindIntegrable.ofGaussianReturn` the five integrability fields at a Gaussian
call bound into a returned value that is quadratic in the draw. A Gaussian log
density read at a Gaussian draw is such a quadratic, so an ELBO whose model and
guide are Gaussian closes both premises here.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.Normal.Quadratic

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.AC
open RePPL.Distributions RePPL.Distributions.Normal
open Polar Polar.Proposal Polar.Family.Kernel
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Dual RePPL.Inference.ADEV.Rules.Integrability RePPL.Inference.ADEV.Rules
open Probability.Analysis.Real
open Probability.Analysis.Logarithm (logIntegral)
open Probability.Analysis (pi)

/-! ### Quadratics in the standard draw -/

/-- A reading of the standard draw that is a quadratic in it,
`a + b * ε + c * ε * ε`. -/
def _root_.RePPL.Inference.ADEV.Distributions.Normal.Quadratic (reading : selection.Carrier → selection.Carrier) :
    Prop :=
  ∃ constant linear square : selection.Carrier,
    ∀ draw, reading draw = add constant (add (mul linear draw) (mul square (mul draw draw)))

/-- The two-point Gauss–Hermite rule: the average of a reading at `1` and `-1`.
It is the standard Normal mean of every quadratic. -/
noncomputable def hermiteMean (reading : selection.Carrier → selection.Carrier) :
    selection.Carrier :=
  div (add (reading one) (reading (neg one))) (selection.ofRat 2)

/-- The standard Normal integrates a quadratic in the draw to its constant
coefficient plus its square coefficient. -/
@[trust_claim] theorem quadratic_mean (constant linear square : selection.Carrier) :
    HasRealIntegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal
      (fun draw => add constant (add (mul linear draw) (mul square (mul draw draw))))
      (add constant square) := by
  have sum :=
    (HasRealIntegral.const (Probability.Analysis.Gaussian.law_isProbability zero one) constant).add
      (((Probability.Analysis.Gaussian.mean_expectation zero one one_positive).smul linear).add
        ((Probability.Analysis.Gaussian.second_moment_expectation zero one one_positive).smul
          square))
  have value : add constant (add (mul linear zero) (mul square (add one (mul zero zero)))) =
      add constant square := by real_grind
  rw [value] at sum
  exact sum

/-- A quadratic is fixed by its readings at `0`, `1` and `-1`. -/
theorem expand {reading : selection.Carrier → selection.Carrier} (quadratic : Quadratic reading)
    (draw : selection.Carrier) :
    reading draw =
      add (reading zero)
        (add (mul (mul (sub (reading one) (reading (neg one))) (inverse (selection.ofRat 2))) draw)
          (mul
            (sub (mul (add (reading one) (reading (neg one))) (inverse (selection.ofRat 2)))
              (reading zero))
            (mul draw draw))) := by
  obtain ⟨constant, linear, square, shape⟩ := quadratic
  rw [shape draw, shape zero, shape one, shape (neg one)]
  real_grind

/-- The standard Normal integrates a quadratic to the two-point rule. -/
@[trust_claim] theorem integral {reading : selection.Carrier → selection.Carrier}
    (quadratic : Quadratic reading) :
    HasRealIntegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal reading (hermiteMean reading) := by
  obtain ⟨constant, linear, square, shape⟩ := quadratic
  have rule : hermiteMean reading = add constant square := by
    unfold hermiteMean
    rw [shape one, shape (neg one)]
    real_grind
  rw [rule]
  exact (quadratic_mean constant linear square).congr fun draw => (shape draw).symm

/-- A reading that is a quadratic in the draw at every step, and that moves at
every draw, has a tangent that is a quadratic in the draw: the quadratic of its
tangents at `0`, `1` and `-1`, by uniqueness of the derivative. -/
@[trust_claim] theorem tangent {reading : selection.Carrier → selection.Carrier → selection.Carrier}
    (quadratic : ∀ step, Quadratic (reading step)) {tangent : selection.Carrier → selection.Carrier}
    (moves : ∀ draw, HasDerivative (fun step => reading step draw) zero (tangent draw)) :
    Quadratic tangent := by
  refine ⟨tangent zero, mul (sub (tangent one) (tangent (neg one))) (inverse (selection.ofRat 2)),
    sub (mul (add (tangent one) (tangent (neg one))) (inverse (selection.ofRat 2))) (tangent zero),
    fun draw => ?_⟩
  have expanded : (fun step => reading step draw) =
      fun step =>
        add (reading step zero)
          (add
            (mul
              (mul (sub (reading step one) (reading step (neg one))) (inverse (selection.ofRat 2)))
              draw)
            (mul
              (sub
                (mul (add (reading step one) (reading step (neg one)))
                  (inverse (selection.ofRat 2)))
                (reading step zero))
              (mul draw draw))) := funext fun step => (quadratic step).expand draw
  have along := moves draw
  rw [expanded] at along
  have built := hasDerivative_add (moves zero)
    (hasDerivative_add
      (hasDerivative_mul
        (hasDerivative_mul (hasDerivative_sub (moves one) (moves (neg one)))
          (hasDerivative_const (inverse (selection.ofRat 2)) zero))
        (hasDerivative_const draw zero))
      (hasDerivative_mul
        (hasDerivative_sub
          (hasDerivative_mul (hasDerivative_add (moves one) (moves (neg one)))
            (hasDerivative_const (inverse (selection.ofRat 2)) zero))
          (moves zero))
        (hasDerivative_const (mul draw draw) zero)))
  rw [HasDerivative.unique along built]
  real_grind

/-- The two-point rule of a reading that moves at `1` and `-1` moves at the
two-point rule of its tangents. -/
@[trust_claim] theorem hermiteMean_hasDerivative
    {reading : selection.Carrier → selection.Carrier → selection.Carrier}
    {tangent : selection.Carrier → selection.Carrier}
    (moves : ∀ draw, HasDerivative (fun step => reading step draw) zero (tangent draw)) :
    HasDerivative (fun step => hermiteMean (reading step)) zero (hermiteMean tangent) := by
  have built := hasDerivative_mul (hasDerivative_add (moves one) (moves (neg one)))
    (hasDerivative_const (inverse (selection.ofRat 2)) zero)
  have same : (fun step => hermiteMean (reading step)) =
      fun step =>
        mul (add (reading step one) (reading step (neg one))) (inverse (selection.ofRat 2)) :=
    funext fun step => div_eq_mul_inverse _ _
  have slope : hermiteMean tangent =
      add (mul (add (tangent one) (tangent (neg one))) (inverse (selection.ofRat 2)))
        (mul (add (reading zero one) (reading zero (neg one))) zero) := by
    unfold hermiteMean
    real_grind
  rw [same, slope]
  exact built

/-- A reading of the standard draw that is affine in it, `a + b * ε`. -/
def Affine (reading : selection.Carrier → selection.Carrier) : Prop :=
  ∃ offset slope : selection.Carrier, ∀ draw, reading draw = add offset (mul slope draw)

/-- Quadratics add. -/
theorem sum {first second : selection.Carrier → selection.Carrier}
    (firstQuadratic : Quadratic first) (secondQuadratic : Quadratic second) :
    Quadratic fun draw => add (first draw) (second draw) := by
  obtain ⟨constant, linear, square, firstShape⟩ := firstQuadratic
  obtain ⟨constant', linear', square', secondShape⟩ := secondQuadratic
  exact ⟨add constant constant', add linear linear', add square square', fun draw => by
    dsimp only
    rw [firstShape draw, secondShape draw]
    real_grind⟩

/-- Quadratics subtract. -/
theorem difference {first second : selection.Carrier → selection.Carrier}
    (firstQuadratic : Quadratic first) (secondQuadratic : Quadratic second) :
    Quadratic fun draw => sub (first draw) (second draw) := by
  obtain ⟨constant, linear, square, firstShape⟩ := firstQuadratic
  obtain ⟨constant', linear', square', secondShape⟩ := secondQuadratic
  exact ⟨sub constant constant', sub linear linear', sub square square', fun draw => by
    dsimp only
    rw [firstShape draw, secondShape draw]
    real_grind⟩

/-- A reading equal to a quadratic at every draw is one. -/
theorem congr {first second : selection.Carrier → selection.Carrier} (quadratic : Quadratic first)
    (same : ∀ draw, first draw = second draw) : Quadratic second := by
  obtain ⟨constant, linear, square, shape⟩ := quadratic
  exact ⟨constant, linear, square, fun draw => (same draw).symm.trans (shape draw)⟩

/-- A Gaussian log density whose point less its mean is affine in the draw is a
quadratic in it: the variance and the normalizer do not move with the draw. -/
@[trust_claim] theorem logDensity {point mean : selection.Carrier → selection.Carrier}
    (variance : selection.Carrier) (affine : Affine fun draw => sub (point draw) (mean draw)) :
    Quadratic fun draw => LogDensity.logDensity (point draw) (mean draw) variance := by
  obtain ⟨offset, slope, shape⟩ := affine
  have centered : ∀ draw, sub (point draw) (mean draw) = add offset (mul slope draw) := shape
  refine ⟨sub (neg (div (mul offset offset) (mul (selection.ofRat 2) variance)))
      (div (logIntegral (mul (mul (selection.ofRat 2) pi) variance)) (selection.ofRat 2)),
    neg (div (mul (mul (selection.ofRat 2) offset) slope) (mul (selection.ofRat 2) variance)),
    neg (div (mul slope slope) (mul (selection.ofRat 2) variance)), fun draw => ?_⟩
  dsimp only
  unfold LogDensity.logDensity
  rw [centered draw]
  generalize logIntegral (mul (mul (selection.ofRat 2) pi) variance) = normalizer
  generalize mul (selection.ofRat 2) variance = spread
  real_grind

/-! ### The interchange premise -/

/-- The interchange premise of `gaussianCall` holds for every loss whose reading
at the affine draw is a quadratic in the standard draw at every step of every
related curve that stays in the loss's domain near zero. The family is the loss
at the affine draw, whose integral at each step is its two-point rule. The
loss's relation gives the pointwise derivative at the draw's jet, which is a
quadratic in the draw by `Quadratic.tangent`, so its integral is its two-point
rule, and that is the derivative of the family's two-point rule. -/
@[trust_claim] theorem quadratic_interchange {context : Ctx}
    (environment : FirstOrderContext context) (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (loss : Loss context (.real .all : FirstOrder (ty% ℝ)))
    (admissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (quadratic : AlongRelated context loss.domain fun curve _ =>
      ∀ step,
        Quadratic fun draw =>
          loss.value (curve step)
            (Carrier.Stock.Real.realLift
              (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))) :
    AlongRelated context loss.domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily RePPL.Inference.ADEV.Distributions.Normal.standardNormal) (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                loss.value (curve step)
                  (Carrier.Stock.Real.realLift
                    (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := (dualValue argument).eval base dualEvidence.pure dualInput
                (loss.dual dualInput
                  (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets (Affine.affineAt (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw))).2) slope := by
  intro curve dualInput related inside
  have admits := admissible curve dualInput related inside
  have quadratics := quadratic curve dualInput related inside
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  let family : IntegralFamily RePPL.Inference.ADEV.Distributions.Normal.standardNormal :=
    { integrand := fun step draw =>
        loss.value (curve step)
          (Carrier.Stock.Real.realLift
            (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))
      value := fun step =>
        hermiteMean fun draw =>
          loss.value (curve step)
            (Carrier.Stock.Real.realLift
              (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))
      certified := fun step => (quadratics step).integral }
  have pointwise : ∀ draw,
      HasDerivative
        (fun step =>
          loss.value (curve step)
            (Carrier.Stock.Real.realLift
              (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw)))
        zero
        (loss.dual dualInput
          (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets (Affine.affineAt (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw))).2 := fun draw =>
            (loss.related curve dualInput related inside _ _
              (RePPL.Inference.ADEV.Distributions.Normal.affine_related argument evidence dualEvidence related admits draw)).2
  exact ⟨admits, family,
    hermiteMean fun draw =>
      (loss.dual dualInput (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets (Affine.affineAt (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw))).2,
    fun _ _ => rfl, pointwise, (Quadratic.tangent quadratics pointwise).integral,
    hermiteMean_hasDerivative pointwise⟩

/-! ### A Gaussian call bound into a return -/

section Return

variable {context : Ctx} (environment : FirstOrderContext context)
  (argument : context ⊢ parameterType)

/-- The bind's loss reads the returned value: the continuation is a point mass
at it, under every reading of the return. -/
@[trust_claim] theorem return_value (loss : Loss context (.real .all : FirstOrder (ty% ℝ)))
    (value : (context, ℝ) ⊢ ℝ) (pure : Pure value)
    (reading : FirstOrderInterpretation (FirstOrderContext.cons (.real .all) environment)
      (.real .all) (.ret value))
    (generated : Generated (FirstOrderContext.cons (.real .all) environment)
      (.real .all : FirstOrder (ty% ℝ)))
    (sound : Sound reading generated (loss.weaken (ty% ℝ))) (input : Env base context)
    (point : (ty% ℝ).denote base) :
    (Loss.bind (environment := environment) (firstType := .real .all) loss reading generated
          sound).value
        input point = loss.value input (value.eval base pure (point, input)) := by
  show signedIntegral (reading.kernel (point, input)) (loss.value input) = _
  rw [FirstOrderInterpretation.kernel_ret_eval pure]
  exact signedIntegral_eq (loss.value_measurable input)
    (Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (loss.value_measurable input))

/-- A certified integral has finite size. -/
theorem size_finite_of_integral {α : Type} {space : Space α} {measure : Measure space}
    {integrand : α → selection.Carrier} {value : selection.Carrier}
    (integral : HasRealIntegral measure integrand value) :
    ENNReal.Finite (lintegral measure fun x => ENNReal.ofReal (abs (integrand x))) := by
  obtain ⟨parts, _⟩ := integral
  exact parts.lintegral_abs_finite

/-- The source bind reads the standard Normal through the returned value at the
affine draw. -/
theorem return_integral (evidence : ValueEvidence environment parameterOrder argument)
    (value : (context, ℝ) ⊢ ℝ)
    (pure : Pure value)
    (input : Env base context) {mean : selection.Carrier}
    (integral : HasRealIntegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal
      (fun draw =>
        (value.eval base pure
          (Carrier.Stock.Real.realLift
              (Affine.affineAt (argument.eval base evidence.pure input) draw),
            input)).val)
      mean) :
    HasRealIntegral
      ((FirstOrderInterpretation.bind
          (Polar.Reading.gaussianReading.subst environment (Polar.Reading.callSubstitution argument)
            (fun boundVar =>
              Meaning.Safe.of_pure
                ((Polar.Reading.callSubstitution_measurable environment argument evidence).pure
                  boundVar)
                _))
          (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)).kernel
        input)
      (fun outcome => outcome.val) mean := by
  rw [bind_return_apply (.real .all) value pure]
  erw [FirstOrderInterpretation.kernel_subst_apply _ Polar.Reading.gaussianReading
    (Polar.Reading.callSubstitution_measurable environment argument evidence).pure
    (fun boundVar => Meaning.Safe.of_pure
      ((Polar.Reading.callSubstitution_measurable environment argument evidence).pure boundVar) _)]
  change HasRealIntegral ((Polar.Reading.gaussianReading.kernel
    (argument.eval base evidence.pure input, ())).map _ _) _ _
  rw [RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine]
  exact Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
    Carrier.Stock.Real.realEquivalence.forward_measurable
    (Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
      (MeasurableMap.comp Carrier.Stock.Real.realEquivalence.forward_measurable
        (MeasurableMap.comp (Evidence.valueMeasurable
          (FirstOrderContext.cons (.real .all) environment) (.real .all) value pure)
          (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ input))))
      integral)

/-- The generated bind of a call into a return reads the standard Normal
through the returned value's dual at the draw's reparameterized jet, at the
unit weight. -/
theorem generated_return_lintegral
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (value : (context, ℝ) ⊢ ℝ) (pure : Pure value)
    (dualInput : Env base (dualCtx context))
    {integrand : (dualTy (ty% ℝ)).denote base × Jet.denote base → ENNReal}
    (measurable : ENNRealMeasurable
      (FirstOrder.space
        (.product (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))) jetFirstOrder))
      integrand) :
    lintegral
        (((Generated.bind
            (RePPL.Inference.ADEV.Distributions.Normal.generated environment (Polar.Reading.callSubstitution argument) dualEvidence)
            (Generated.ret (result := .real .all) value pure)).interpretation).kernel
          dualInput)
        integrand =
      lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun draw =>
        integrand
          ((dualValue value).eval base (dualValue_pure pure)
              (RePPL.Inference.ADEV.Distributions.Normal.drawJet ((dualValue argument).eval base dualEvidence.pure dualInput)
                  (Affine.affineAt
                    (RePPL.Inference.ADEV.Distributions.Normal.primalOf ((dualValue argument).eval base dualEvidence.pure dualInput))
                    draw),
                dualInput),
            (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero)) := by
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  let run := Generated.pointRun (environment := environment) (firstType := .real .all)
    (Generated.ret (result := .real .all) value pure)
  dsimp only [Generated.bind]
  erw [FirstOrderInterpretation.kernel_bind_apply (entry_firstOrder (.real .all : FirstOrder (ty% ℝ))) _
    ((FirstOrderInterpretation.ret (o := dual_firstOrder (.real .all : FirstOrder (ty% ℝ)))
      (Generated.entryDual_pure (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))).total)).bind run)]
  rw [Measure.lintegral_bind _ _ measurable]
  simp only [RePPL.Inference.ADEV.Distributions.Normal.generated]
  erw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder parameterOrder) dualEvidence.pure
      (k := RePPL.Inference.ADEV.Distributions.Normal.drawnReading environment),
    bind_return_apply (.real .all) RePPL.Inference.ADEV.Distributions.Normal.drawReturn (RePPL.Inference.ADEV.Distributions.Normal.drawEvidence environment).pure,
    FirstOrderInterpretation.kernel_subst_apply _ Polar.Reading.gaussianReading
      (RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_measurable environment).pure
      (fun boundVar => Meaning.Safe.of_pure
        ((RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_measurable environment).pure boundVar) _)]
  erw [RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_eval]
  change lintegral ((Polar.Reading.gaussianReading.kernel (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets, ())).map _ _) _ = _
  rw [RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine]
  erw [Measure.map_comp]
  rw [lintegral_map _ _ _ (Kernel.lintegral_measurable _ measurable)]
  refine lintegral_congr _ fun draw => ?_
  rw [Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder (.real .all : FirstOrder (ty% ℝ)))
      (by simp [Core.Pure, Phrase.admitted, Ty.total]) _ run,
    bind_return_apply (entry_firstOrder (.real .all : FirstOrder (ty% ℝ))) _
      (by simp [Core.Pure, Phrase.admitted, Body.mul, Ty.total]),
    FirstOrderInterpretation.kernel_rename_apply _
      (Generated.ret (environment := FirstOrderContext.cons (.real .all) environment)
        (result := .real .all) value pure).interpretation,
    skipPair_eval, Generated.ret_kernel, Measure.map_dirac, lintegral_dirac _ _ measurable]
  simp only [binary, Body.mul, RePPL.Inference.ADEV.Distributions.Normal.drawReturn, RePPL.Inference.ADEV.Distributions.Normal.drawTangent, unitJet, RePPL.Inference.ADEV.Distributions.Normal.drawJet,
    phrase_eval, Var.get, BinaryOp.eval, widenValue_eval_val]
  refine congrArg
    (fun weight =>
      integrand
        ((dualValue value).eval base (dualValue_pure pure)
            (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets (Affine.affineAt (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw), dualInput),
          weight))
    (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · show mul (selection.ofRat 1) (selection.ofRat 1) = one
    rw [ofRat_one, mul_one]
  · show add (mul (selection.ofRat 0) (selection.ofRat 1))
        (mul (selection.ofRat 1) (selection.ofRat 0)) = zero
    simp only [ofRat_one, ofRat_zero, mul_one, mul_zero, add_zero]

/-- A Gaussian call bound into a returned value is integrable along every
related curve that stays in the domain near zero, when the returned value is a
quadratic in the standard draw at every step. The joint law is the standard
Normal pushed through the value at the affine draw, whose mean is its two-point
rule. Every generated fiber is a point mass. The generated readouts, at the
unit weight the call's draw carries, are the value's dual at the draw's jet:
its primal is the quadratic at the curve's start, and its tangent is the
quadratic `Quadratic.tangent` gives, so both have finite size. -/
@[trust_claim] theorem BindIntegrable.ofGaussianReturn
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (value : (context, ℝ) ⊢ ℝ)
    (pure : Pure value)
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (valueAdmissible : AlongRelated context domain fun curve _ =>
      ∀ point, Admissible .two value pure (point, curve zero))
    (quadratic : AlongRelated context domain fun curve _ =>
      ∀ step,
        Quadratic fun draw =>
          (value.eval base pure
            (Carrier.Stock.Real.realLift
                (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw),
              curve step)).val) :
    AlongRelated context domain fun curve dualInput =>
      BindIntegrable
        (Polar.Reading.gaussianReading.subst environment (Polar.Reading.callSubstitution argument)
          (fun boundVar =>
            Meaning.Safe.of_pure
              ((Polar.Reading.callSubstitution_measurable environment argument evidence).pure
                boundVar)
              _))
        (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)
        (RePPL.Inference.ADEV.Distributions.Normal.generated environment (Polar.Reading.callSubstitution argument) dualEvidence)
        (Generated.ret (result := .real .all) value pure) (Loss.identity context domain).toLossData
        curve dualInput .two := by
  intro curve dualInput related inside
  have admits := admissible curve dualInput related inside
  have quadratics := quadratic curve dualInput related inside
  let loss := (Loss.identity context domain).toLossData
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  let jet := fun draw =>
    (dualValue value).eval base (dualValue_pure pure)
      (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets (Affine.affineAt (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw), dualInput)
  have valueRelated : ∀ draw,
      Related .two (ty% ℝ)
        (fun step =>
          value.eval base pure
            (Carrier.Stock.Real.realLift
                (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw),
              curve step))
        (jet draw) := fun draw =>
          dualValue_related value pure
            (⟨RePPL.Inference.ADEV.Distributions.Normal.affine_related argument evidence dualEvidence related admits draw, related⟩ :
              EnvRelated .two (.real .all :: context)
                (fun step =>
                  (Carrier.Stock.Real.realLift
                      (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw),
                    curve step))
                (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets (Affine.affineAt (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw), dualInput))
            (valueAdmissible curve dualInput related inside _)
  have primalAt : ∀ draw,
      loss.primalReadout dualInput
          (jet draw, (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero)) =
        (value.eval base pure
          (Carrier.Stock.Real.realLift
              (Affine.affineAt (argument.eval base evidence.pure (curve zero)) draw),
            curve zero)).val := by
    intro draw
    show mul (jet draw).1.val one = _
    rw [mul_one]
    exact (valueRelated draw).1.symm
  have tangentAt : ∀ draw,
      loss.tangentReadout dualInput
          (jet draw, (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero)) =
        (jet draw).2.val := by
    intro draw
    show add (mul (jet draw).2.val one) (mul (jet draw).1.val zero) = _
    rw [mul_one, mul_zero, add_zero]
  have tangentQuadratic := Quadratic.tangent quadratics fun draw => (valueRelated draw).2
  have primalFinite : ENNReal.Finite (lintegral
    (((Generated.bind
        (RePPL.Inference.ADEV.Distributions.Normal.generated environment (Polar.Reading.callSubstitution argument) dualEvidence)
        (Generated.ret (result := .real .all) value pure)).interpretation).kernel
      dualInput)
    fun outcome => ENNReal.ofReal (abs (loss.primalReadout dualInput outcome))) := by
    rw [generated_return_lintegral environment argument dualEvidence value pure dualInput
        (abs_measurable (loss.primalReadout_measurable dualInput))]
    exact size_finite_of_integral
      ((quadratics zero).integral.congr fun draw => (primalAt draw).symm)
  have tangentFinite : ENNReal.Finite (lintegral
    (((Generated.bind
        (RePPL.Inference.ADEV.Distributions.Normal.generated environment (Polar.Reading.callSubstitution argument) dualEvidence)
        (Generated.ret (result := .real .all) value pure)).interpretation).kernel
      dualInput)
    fun outcome => ENNReal.ofReal (abs (loss.tangentReadout dualInput outcome))) := by
    rw [generated_return_lintegral environment argument dualEvidence value pure dualInput
        (abs_measurable (loss.tangentReadout_measurable dualInput))]
    exact size_finite_of_integral
      (tangentQuadratic.integral.congr fun draw => (tangentAt draw).symm)
  exact { source_size := NearZeroOn.of_forall fun step =>
            size_finite_of_integral (return_integral environment argument evidence value pure
              (curve step) (quadratics step).integral)
          primal_size := primalFinite
          tangent_size := tangentFinite
          primal_fibers := Measure.ae_of_forall fun _ => by
            show ∃ mean, HasRealIntegral _ (loss.primalReadout dualInput) mean
            rw [Generated.ret_kernel]
            exact (IntegrableEnvelope.dirac _ (loss.primalReadout_measurable dualInput)).integral
          tangent_fibers := Measure.ae_of_forall fun _ => by
            show ∃ mean, HasRealIntegral _ (loss.tangentReadout dualInput) mean
            rw [Generated.ret_kernel]
            exact (IntegrableEnvelope.dirac _ (loss.tangentReadout_measurable dualInput)).integral }

end Return

end RePPL.Inference.ADEV.Distributions.Normal.Quadratic
