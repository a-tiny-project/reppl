module
import RePPL.Inference.Density.Likelihood
import RePPL.Inference.Density.Kind
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Measurable.Evidence

public import RePPL.Inference.ADEV.Distributions.DiagonalNormal
public import RePPL.Inference.ADEV.Rules.Integrability
meta import Trust.Claim

@[expose] public section

/-! # Quadratic envelopes of the diagonal Normal's reparameterized readings

The summary's premise (`Interchange`) asks the derivative of a reparameterized
expectation to pass under the standard vector's integral. A reading of the
noise `ε` through `w = μ + exp ρ ⊙ ε` grows with `ε`, so no constant bounds it,
but the standard vector integrates every quadratic. `QuadraticEnvelope` bounds a
reading by multiples of the weight `1 + Σ_d ε_d²`, whose standard mean is
`1 + D` (`standardVector_weight`): the reading by `size · weight` at every
input, and its increments near zero along a related curve by
`|step| · slope · weight`. A bound `A + B‖ε‖₁ + C‖ε‖²` is one of these, since
`|x| ≤ 1 + x²`.

`QuadraticEnvelope.dominated` turns an envelope into dominated difference
quotients under the standard vector. `dominated_interchange` discharges the
summary's premise from an envelope of the loss's reparameterized reading: each
noise's derivative is the loss's tangent at the draw's jets, because the
reparameterized draw is related to them (`affineVector_related`), and dominated
convergence moves the derivative under the integral. Nothing about the exchange
is assumed.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope

open RePPL.Distributions RePPL.Distributions.DiagonalNormal
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Dual RePPL.Inference.ADEV.Rules.Integrability RePPL.Inference.ADEV.Rules
open Probability.Analysis.Real
open Probability.Analysis (exp hasDerivative_exp)

variable {D : Nat}

/-! ### The weight -/

/-- A sum of nonnegative reals is nonnegative. -/
private theorem listSum_nonnegative {ι : Type} (values : ι → selection.Carrier)
    (nonnegative : ∀ key, le zero (values key)) :
    (keys : List ι) → le zero (additiveLaws.listSum (keys.map values))
  | [] => le_refl zero
  | key :: keys => by
      have head := nonnegative key
      have rest := listSum_nonnegative values nonnegative keys
      show le zero (add (values key) (additiveLaws.listSum (keys.map values)))
      real_grind

/-- A draw's sum of squares is nonnegative. -/
theorem squareSum_nonnegative (point : Law.Draw D) : le zero (Law.squareSum point) :=
  listSum_nonnegative (fun index => mul (point index).val (point index).val)
    (fun index => mul_self_nonnegative (point index).val) _

/-- The weight of a noise: `1 + Σ_d ε_d²`. -/
noncomputable def weight (noise : Law.Draw D) : selection.Carrier := add one (Law.squareSum noise)

theorem weight_nonnegative (noise : Law.Draw D) : le zero (weight noise) := by
  have squares := squareSum_nonnegative noise
  have unit := le_of_lt one_positive
  show le zero (add one (Law.squareSum noise))
  real_grind

/-- The weight's standard mean: one, and one more per lane. -/
noncomputable def weightMean (D : Nat) : selection.Carrier :=
  add one (additiveLaws.listSum ((Shape.enumerate [D]).map fun _ => one))

/-- Under the standard vector the weight has mean `1 + D`. -/
@[trust_claim] theorem standardVector_weight (D : Nat) :
    HasRealIntegral (Law.standardVector D) weight (weightMean D) :=
  (HasRealIntegral.const (Law.standardVector_isProbability D) one).add
    (Law.standardVector_squareSum D)

/-! ### Envelopes -/

/-- Bounds on a reparameterized reading, quadratic in the noise. `size · weight`
bounds the reading at every input and noise. Along a related curve that stays
in the domain near zero there is one neighborhood of zero, chosen before the
noise, on which `slope · weight` bounds the reading's increment per unit step
at every noise. -/
structure QuadraticEnvelope (context : Ctx) (domain : Env base context → Prop)
    (reading : Env base context → Law.Draw D → selection.Carrier)
    (size : Env base context → selection.Carrier)
    (slope : Env base (dualCtx context) → selection.Carrier) : Prop where
  size_le : ∀ input noise, le (abs (reading input noise)) (mul (size input) (weight noise))
  slope_nonnegative : ∀ dualInput, le zero (slope dualInput)
  near : AlongRelated context domain fun curve dualInput =>
    NearZeroOn .two fun step => ∀ noise,
      le (abs (sub (reading (curve step) noise) (reading (curve zero) noise)))
        (mul (abs step) (mul (slope dualInput) (weight noise)))

namespace QuadraticEnvelope

variable {context : Ctx} {domain : Env base context → Prop}
  {reading other : Env base context → Law.Draw D → selection.Carrier}
  {size : Env base context → selection.Carrier}
  {slope : Env base (dualCtx context) → selection.Carrier}

/-- Bounds on a reading bound every reading equal to it. -/
theorem congr (envelope : QuadraticEnvelope context domain reading size slope)
    (equal : ∀ input noise, other input noise = reading input noise) :
    QuadraticEnvelope context domain other size slope := by
  have same : other = reading := funext fun input => funext (equal input)
  subst same
  exact envelope

/-- A quadratic envelope certifies a measurable reading's integral under the
standard vector, since `size · weight` dominates it. -/
theorem integrable {input : Env base context}
    (measurable : MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all) borel
      (reading input))
    (envelope : QuadraticEnvelope context domain reading size slope) :
    ∃ integral, HasRealIntegral (Law.standardVector D) (reading input) integral :=
  (hasRealIntegral_of_ae_dominated measurable
    (Measure.ae_of_forall fun noise => envelope.size_le input noise)
    ((standardVector_weight D).smul (size input))).2

/-- A quadratic envelope dominates the reading's difference quotients under the
standard vector: `size · weight` certifies the integral at every parameter,
and `slope · weight` is the dominator. -/
@[trust_claim] theorem dominated
    (measurable : ∀ input,
      MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all) borel (reading input))
    (envelope : QuadraticEnvelope context domain reading size slope) :
    AlongRelated context domain fun curve _ =>
      ∃ family : IntegralFamily (Law.standardVector D),
        (∀ step noise, family.integrand step noise = reading (curve step) noise) ∧
          HasDominatedDifferenceQuotients family zero := by
  intro curve dualInput related inside
  have slice : ∀ input,
      ∃ integral, HasRealIntegral (Law.standardVector D) (reading input) integral := fun input =>
        envelope.integrable (measurable input)
  refine ⟨⟨fun step noise => reading (curve step) noise,
      fun step => Classical.choose (slice (curve step)),
      fun step => Classical.choose_spec (slice (curve step))⟩,
    fun _ _ => rfl, ?_⟩
  obtain ⟨radius, radiusPositive, near⟩ := envelope.near curve dualInput related inside
  refine ⟨radius, fun noise => mul (slope dualInput) (weight noise),
    mul (slope dualInput) (weightMean D), radiusPositive,
    (standardVector_weight D).smul (slope dualInput),
    fun noise => mul_nonnegative (envelope.slope_nonnegative dualInput) (weight_nonnegative noise),
    ?_⟩
  intro displacement nonzero small noise
  exact secant_le_of_increment (curve := fun step => reading (curve step) noise)
    (Side.two.along_nonzero nonzero) (near displacement small noise)

end QuadraticEnvelope

/-! ### The interchange -/

/-- Along a curve of parameters related to their jets, the reparameterized draw
of a fixed noise is related to the draw's reparameterized jets. Lane `d` moves
as `μ_d + exp ρ_d · ε_d`, whose tangent `μ'_d + exp ρ_d · ρ'_d · ε_d` is
`μ'_d + (w_d - μ_d) · ρ'_d`. -/
@[trust_claim] theorem affineVector_related {curve : selection.Carrier → Law.Parameter D}
    {jets : (RePPL.Inference.ADEV.Distributions.DiagonalNormal.ParameterJets D).denote base}
    (related : Related .two (Code.parameterType D) curve jets) (noise : Law.Draw D) :
    Related .two (ty% ℝ^[D]) (fun step => Law.affineVector (curve step) noise)
      (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise)) := by
  intro index
  have meanStart : ((curve zero).1 index).val = (jets.1 index).1.val := (related.1 index).1
  have scaleStart : ((curve zero).2 index).val = (jets.2 index).1.val := (related.2 index).1
  have meanMoving : HasDerivative (fun step => ((curve step).1 index).val) zero
      (jets.1 index).2.val := hasDerivativeOn_two_iff.mp (related.1 index).2
  have scaleMoving : HasDerivative (fun step => ((curve step).2 index).val) zero
      (jets.2 index).2.val := hasDerivativeOn_two_iff.mp (related.2 index).2
  refine ⟨?_, ?_⟩
  · show Law.laneAffine ((curve zero).1 index).val ((curve zero).2 index).val (noise index).val =
      Law.laneAffine (jets.1 index).1.val (jets.2 index).1.val (noise index).val
    rw [meanStart, scaleStart]
  · have scale := hasDerivative_comp (hasDerivative_exp ((curve zero).2 index).val) scaleMoving
    have scaled := hasDerivative_mul scale (hasDerivative_const (noise index).val zero)
    have moving := hasDerivative_add meanMoving scaled
    have tangent : add (jets.1 index).2.val
          (add (mul (mul (exp ((curve zero).2 index).val) (jets.2 index).2.val) (noise index).val)
            (mul (exp ((curve zero).2 index).val) zero)) =
        RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawTangent jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise) index := by
      show _ = add (jets.1 index).2.val
          (mul
            (sub (Law.laneAffine (jets.1 index).1.val (jets.2 index).1.val (noise index).val)
              (jets.1 index).1.val)
            (jets.2 index).2.val)
      unfold Law.laneAffine
      rw [add_sub_self, scaleStart, mul_zero, add_zero]
      real_grind
    refine hasDerivativeOn_two_iff.mpr ?_
    show HasDerivative
      (fun step =>
        Law.laneAffine ((curve step).1 index).val ((curve step).2 index).val (noise index).val)
      zero (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawTangent jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise) index)
    rw [← tangent]
    exact moving

/-- The summary's premise from a quadratic envelope of the loss's
reparameterized reading, where the argument is admissible. The envelope
dominates the difference quotients, each noise's derivative is the loss's
tangent at the draw's jets, and dominated convergence moves the derivative
under the integral. -/
@[trust_claim] theorem dominated_interchange {context : Ctx}
    (argument : context ⊢ Code.parameterType D) (pure : Pure argument)
    (dualPure : Pure (dualValue argument))
    (loss : Loss context (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])))
    (admissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two argument pure (curve zero))
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : QuadraticEnvelope context loss.domain
      (fun input noise => loss.value input (Law.affineVector (argument.eval base pure input) noise))
      size slope) : RePPL.Inference.ADEV.Distributions.DiagonalNormal.Interchange argument pure dualPure loss := by
  intro curve dualInput related inside
  have admits := admissible curve dualInput related inside
  obtain ⟨family, agrees, dominated⟩ := envelope.dominated
    (fun input => MeasurableMap.comp (loss.value_measurable input)
      (Law.affineVector_measurable (argument.eval base pure input)))
    curve dualInput related inside
  let jets := (dualValue argument).eval base dualPure dualInput
  have parametersRelated : Related .two (Code.parameterType D)
      (fun step => argument.eval base pure (curve step)) jets :=
    dualValue_related argument pure related admits
  have pointwise : HasPointwiseDerivative family zero fun noise =>
    (loss.dual dualInput (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise))).2 := by
    intro noise
    have lossRelated :=
      loss.related curve dualInput related inside _ _ (affineVector_related parametersRelated noise)
    have same : (fun step => family.integrand step noise) =
        fun step =>
          loss.value (curve step) (Law.affineVector (argument.eval base pure (curve step)) noise) :=
      funext fun step => agrees step noise
    rw [same]
    exact lossRelated.2
  obtain ⟨derivative, differentiates⟩ := differentiatesUnderIntegral_of_dominated dominated
    pointwise (MeasurableMap.comp (Space.second_measurable _ _)
      (MeasurableMap.comp (loss.dual_measurable dualInput) (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets_measurable jets)))
  exact ⟨admits, family, derivative, agrees, differentiates⟩

/-! ### A returned value -/

/-- The loss a bind hands its source, when the continuation returns a pure
value, is the loss at the value: the return's kernel is a point mass there. -/
theorem bind_ret_value {context : Ctx} {environment : FirstOrderContext context} {first ty : Ty}
    {firstType : FirstOrder first} {result : FirstOrder ty} {shape : ReadoutShape}
    (loss : Loss context result) {value : Val (first :: context) ty} (pure : Pure value)
    (generated : Generated (FirstOrderContext.cons firstType environment) result shape)
    (sound : Sound
      (FirstOrderInterpretation.ret (e := FirstOrderContext.cons firstType environment)
        (o := result) (value := value) pure)
      generated (loss.weaken first))
    (input : Env base context) (point : first.denote base) :
    (Loss.bind (environment := environment) (firstType := firstType) loss
          (FirstOrderInterpretation.ret (e := FirstOrderContext.cons firstType environment)
            (o := result) (value := value) pure)
          generated sound).value
        input point = loss.value input (value.eval base pure (point, input)) := by
  show signedIntegral
      ((FirstOrderInterpretation.ret (e := FirstOrderContext.cons firstType environment)
          (o := result) (value := value) pure).kernel
        (point, input))
      (loss.value input) = _
  rw [FirstOrderInterpretation.kernel_ret_eval pure]
  exact signedIntegral_eq (loss.value_measurable input)
    (Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (loss.value_measurable input))

/-- The summary's premise at a bind whose continuation returns a pure value,
from a quadratic envelope of the loss at the value's reparameterized reading. -/
@[trust_claim] theorem ret_interchange {context : Ctx} {environment : FirstOrderContext context}
    (argument : context ⊢ Code.parameterType D) (pure : Pure argument)
    (dualPure : Pure (dualValue argument)) (loss : Loss context (.real .all : FirstOrder (ty% ℝ)))
    {value : (context, ℝ^[D]) ⊢ ℝ} (valuePure : Pure value) {shape : ReadoutShape}
    (generated : Generated (FirstOrderContext.cons (.tensor [D] (.real .all)) environment)
      (.real .all : FirstOrder (ty% ℝ)) shape)
    (sound : Sound
      (FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons (.tensor [D] (.real .all)) environment) (o := .real .all)
        (value := value) valuePure)
      generated (loss.weaken (ty% ℝ^[D])))
    (admissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two argument pure (curve zero))
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : QuadraticEnvelope context loss.domain
      (fun input noise =>
        loss.value input
          (value.eval base valuePure
            (Law.affineVector (argument.eval base pure input) noise, input)))
      size slope) :
    RePPL.Inference.ADEV.Distributions.DiagonalNormal.Interchange argument pure dualPure
      (Loss.bind (environment := environment) (firstType := .tensor [D] (.real .all)) loss
        (FirstOrderInterpretation.ret
          (e := FirstOrderContext.cons (.tensor [D] (.real .all)) environment) (o := .real .all)
          (value := value) valuePure)
        generated sound) :=
  dominated_interchange argument pure dualPure _ admissible
    (envelope.congr fun input _ =>
      bind_ret_value (environment := environment) (firstType := .tensor [D] (.real .all)) loss
        valuePure generated sound input _)

/-! ### Integrability of a draw and a return -/

section Integrability

variable {context : Ctx} {environment : FirstOrderContext context}

/-- The unit weight jet times itself has primal one. -/
private theorem unit_square : mul (selection.ofRat 1) (selection.ofRat 1) = one := by
  show mul (selection.ofRat 1) (selection.ofRat 1) = one
  rw [ofRat_one, mul_one]

/-- The unit weight jet times itself has tangent zero. -/
private theorem unit_square_tangent :
    add (mul (selection.ofRat 0) (selection.ofRat 1))
        (mul (selection.ofRat 1) (selection.ofRat 0)) = zero := by
  show add (mul (selection.ofRat 0) (selection.ofRat 1))
      (mul (selection.ofRat 1) (selection.ofRat 0)) = zero
  rw [ofRat_zero, ofRat_one, mul_zero, zero_mul, add_zero]

/-- Under the generated bind of the summary's program and a returned value, an
integrand integrates through the standard vector: the generated draw is the
standard vector pushed through the draw's jets at the unit weight, and the
return is a point mass at the value's dual there. -/
theorem generated_bind_lintegral
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] context)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (substitution .head)))
    (value : (context, ℝ^[D]) ⊢ ℝ) (pure : Pure value)
    (dualInput : Env base (dualCtx context))
    {integrand : (Ty.product (dualTy (.real .all)) Jet).denote base → ENNReal}
    (measurable : ENNRealMeasurable
      (FirstOrder.space
        (.product (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))) jetFirstOrder))
      integrand) :
    lintegral
        ((Generated.bind (RePPL.Inference.ADEV.Distributions.DiagonalNormal.generated environment substitution dualEvidence)
            (Generated.ret (result := .real .all) value pure)).interpretation.kernel
          dualInput)
        integrand =
      lintegral (Law.standardVector D) fun noise =>
        integrand
          ((dualValue value).eval base (dualValue_pure pure)
              (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets
                  ((dualValue (substitution .head)).eval base dualEvidence.pure dualInput)
                  (Law.affineVector
                    (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf
                      ((dualValue (substitution .head)).eval base dualEvidence.pure dualInput))
                    noise),
                dualInput),
            (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) (selection.ofRat 1)),
              Carrier.Stock.Real.realLift (add (mul (selection.ofRat 0) (selection.ofRat 1))
                (mul (selection.ofRat 1) (selection.ofRat 0))))) := by
  let run := Generated.pointRun (environment := environment)
    (firstType := (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])))
    (Generated.ret (result := .real .all) value pure)
  dsimp only [Generated.bind]
  erw [FirstOrderInterpretation.kernel_bind_apply
    (entry_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))) _
    ((FirstOrderInterpretation.ret
      (o := dual_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])))
      (Generated.entryDual_pure
        (dual_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))).total)).bind run)]
  rw [RePPL.Inference.ADEV.Distributions.DiagonalNormal.generated_kernel]
  erw [Measure.bind_map, Measure.lintegral_bind _ _ measurable]
  refine lintegral_congr _ fun noise => ?_
  rw [Kernel.precomp_apply, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_bind
      (dual_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])))
      (by simp [Core.Pure, Phrase.admitted, Ty.total]) _ run,
    bind_return_apply (entry_firstOrder (.real .all : FirstOrder (ty% ℝ))) _
      (by simp [Core.Pure, Phrase.admitted, Body.mul, Ty.total]),
    FirstOrderInterpretation.kernel_rename_apply _
      (Generated.ret (environment := FirstOrderContext.cons (.tensor [D] (.real .all)) environment)
        value pure).interpretation,
    skipPair_eval, Generated.ret_kernel, Measure.map_dirac]
  simp only [Body.mul, phrase_eval, Var.get, BinaryOp.eval, widenValue_eval_val]
  exact lintegral_dirac _ _ measurable

/-- The bind of a diagonal Normal call and a returned value with a quadratic
envelope is integrable along a related curve that stays in the domain near
zero, where the argument is admissible at the curve's start and the value at
every draw there. Under the source bind the value is the standard vector pushed
through the reparameterized value, within `size · weight`. The generated bind
reads the value's dual at the draw's jets: its value is the value at the
curve's start, within `size · weight`, and its tangent is the derivative there,
within `slope · weight`. Every generated fiber is a point mass. -/
@[trust_claim] theorem BindIntegrable.ofDiagonalNormalReturn
    {argument : context ⊢ Code.parameterType D}
    (evidence : ValueEvidence environment (Code.parameterOrder D) argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue argument))
    {value : (context, ℝ^[D]) ⊢ ℝ} {pure : Pure value}
    (domain : Env base context → Prop) {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (envelope : QuadraticEnvelope context domain
      (fun input noise =>
        (value.eval base pure
          (Law.affineVector (argument.eval base evidence.pure input) noise, input)).val)
      size slope)
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (related : EnvRelated .two context curve dualInput)
    (inside : NearZeroOn .two fun step => domain (curve step))
    (admissible : Admissible .two argument evidence.pure (curve zero))
    (valueAdmissible : ∀ point, Admissible .two value pure (point, curve zero)) :
    BindIntegrable
      ((Code.diagonalNormalReading D).subst environment (Law.callSubstitution argument)
        (fun boundVar =>
          Meaning.Safe.of_pure
            ((RePPL.Inference.ADEV.Distributions.DiagonalNormal.callSubstitution_measurable environment argument evidence).pure boundVar) _))
      (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)
      (RePPL.Inference.ADEV.Distributions.DiagonalNormal.generated environment (Law.callSubstitution argument) dualEvidence)
      (Generated.ret (result := .real .all) value pure) (Loss.identity context domain).toLossData
      curve dualInput := by
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  have valueMeasurable : ValueMeasurable
      (FirstOrderContext.cons (.tensor [D] (.real .all)) environment) (.real .all) value pure :=
    Evidence.valueMeasurable _ _ value pure
  have drawn : ∀ input,
      MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all) borel (fun noise =>
        (value.eval base pure
          (Law.affineVector (argument.eval base evidence.pure input) noise,
            input)).val) := fun input =>
              MeasurableMap.comp (real_inclusion_measurable .all)
                (MeasurableMap.comp valueMeasurable
                  (Space.pair_measurable (Law.affineVector_measurable _)
                    (MeasurableMap.constant _ _ input)))
  have parametersRelated : Related .two (Code.parameterType D)
      (fun step => argument.eval base evidence.pure (curve step)) jets :=
    dualValue_related argument evidence.pure related admissible
  have jetBounds : ∀ noise,
      le
          (abs ((dualValue value).eval base (dualValue_pure pure)
            (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)).1.val)
          (mul (size (curve zero)) (weight noise)) ∧
        le
          (abs ((dualValue value).eval base (dualValue_pure pure)
            (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)).2.val)
          (mul (slope dualInput) (weight noise)) := by
    intro noise
    have jet := dualValue_related value pure
      (curve := fun step =>
        (Law.affineVector (argument.eval base evidence.pure (curve step)) noise, curve step))
      (dual := (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput))
      ⟨affineVector_related parametersRelated noise, related⟩ (valueAdmissible _)
    have start : (value.eval base pure
          (Law.affineVector (argument.eval base evidence.pure (curve zero)) noise,
            curve zero)).val =
        ((dualValue value).eval base (dualValue_pure pure)
          (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)).1.val :=
      jet.1
    refine ⟨?_, ?_⟩
    · rw [← start]
      exact envelope.size_le (curve zero) noise
    · exact derivative_le_of_increment jet.2
        ((envelope.near curve dualInput related inside).mono fun _ bound => bound noise)
  have jetsMeasurable : MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all)
      (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))).space (fun noise =>
        (dualValue value).eval base (dualValue_pure pure)
          (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)) :=
    MeasurableMap.comp
      (Evidence.valueMeasurable
        (dual_firstOrderContext (FirstOrderContext.cons (.tensor [D] (.real .all)) environment))
        (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))) _ (dualValue_pure pure))
      (Space.pair_measurable (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets_measurable jets) (MeasurableMap.constant _ _ dualInput))
  refine ⟨NearZeroOn.of_forall fun step => ?_, ?_, ?_, ?_, ?_⟩
  · show ENNReal.Finite (lintegral
      ((FirstOrderInterpretation.bind
          ((Code.diagonalNormalReading D).subst environment (Law.callSubstitution argument)
            (fun boundVar =>
              Meaning.Safe.of_pure
                ((RePPL.Inference.ADEV.Distributions.DiagonalNormal.callSubstitution_measurable environment argument evidence).pure boundVar) _))
          (FirstOrderInterpretation.ret (o := .real .all) (value := value) pure)).kernel
        (curve step))
      fun outcome => ENNReal.ofReal (abs outcome.val))
    rw [bind_return_apply (.tensor [D] (.real .all)) value pure]
    erw [lintegral_map _ _ _
      (integrand := fun outcome : (Ty.real .all).denote base => ENNReal.ofReal (abs outcome.val))
      (abs_measurable (real_inclusion_measurable .all))]
    erw [FirstOrderInterpretation.kernel_subst_apply _ (Code.diagonalNormalReading D)
      (RePPL.Inference.ADEV.Distributions.DiagonalNormal.callSubstitution_measurable environment argument evidence).pure
      (fun boundVar => Meaning.Safe.of_pure
        ((RePPL.Inference.ADEV.Distributions.DiagonalNormal.callSubstitution_measurable environment argument evidence).pure boundVar) _)]
    change ENNReal.Finite (lintegral ((Code.diagonalNormalReading D).kernel
      (argument.eval base evidence.pure (curve step), ()))
      fun point => ENNReal.ofReal (abs (value.eval base pure (point, curve step)).val))
    rw [Law.diagonalNormal_affine,
      lintegral_map _ _ _
        (integrand := fun point =>
          ENNReal.ofReal (abs (value.eval base pure (point, curve step)).val))
        (abs_measurable (MeasurableMap.comp (real_inclusion_measurable .all)
          (MeasurableMap.comp valueMeasurable
            (Space.pair_measurable (MeasurableMap.identity _)
              (MeasurableMap.constant _ _ (curve step))))))]
    exact (hasRealIntegral_of_ae_dominated (drawn (curve step))
      (Measure.ae_of_forall fun noise => envelope.size_le (curve step) noise)
      ((standardVector_weight D).smul (size (curve step)))).1
  · rw [generated_bind_lintegral (Law.callSubstitution argument) dualEvidence value pure dualInput
        (abs_measurable
          ((Loss.identity context domain).toLossData.primalReadout_measurable dualInput))]
    refine (hasRealIntegral_of_ae_dominated
      (integrand := fun noise =>
        mul
          ((dualValue value).eval base (dualValue_pure pure)
            (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)).1.val
          (mul (selection.ofRat 1) (selection.ofRat 1)))
      (measurable_mul
        (MeasurableMap.comp (real_inclusion_measurable .all)
          (MeasurableMap.comp (Space.first_measurable _ _) jetsMeasurable))
        (MeasurableMap.constant _ _ _))
      (Measure.ae_of_forall fun noise => ?_) ((standardVector_weight D).smul (size (curve zero)))).1
    show le (abs (mul _ (mul (selection.ofRat 1) (selection.ofRat 1)))) _
    rw [unit_square, mul_one]
    exact (jetBounds noise).1
  · rw [generated_bind_lintegral (Law.callSubstitution argument) dualEvidence value pure dualInput
        (abs_measurable
          ((Loss.identity context domain).toLossData.tangentReadout_measurable dualInput))]
    refine (hasRealIntegral_of_ae_dominated
      (integrand := fun noise =>
        add
          (mul
            ((dualValue value).eval base (dualValue_pure pure)
              (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)).2.val
            (mul (selection.ofRat 1) (selection.ofRat 1)))
          (mul
            ((dualValue value).eval base (dualValue_pure pure)
              (RePPL.Inference.ADEV.Distributions.DiagonalNormal.drawJets jets (Law.affineVector (RePPL.Inference.ADEV.Distributions.DiagonalNormal.primalOf jets) noise), dualInput)).1.val
            (add (mul (selection.ofRat 0) (selection.ofRat 1))
              (mul (selection.ofRat 1) (selection.ofRat 0)))))
      (measurable_add
        (measurable_mul
          (MeasurableMap.comp (real_inclusion_measurable .all)
            (MeasurableMap.comp (Space.second_measurable _ _) jetsMeasurable))
          (MeasurableMap.constant _ _ _))
        (measurable_mul
          (MeasurableMap.comp (real_inclusion_measurable .all)
            (MeasurableMap.comp (Space.first_measurable _ _) jetsMeasurable))
          (MeasurableMap.constant _ _ _)))
      (Measure.ae_of_forall fun noise => ?_) ((standardVector_weight D).smul (slope dualInput))).1
    show le
      (abs (add (mul _ (mul (selection.ofRat 1) (selection.ofRat 1)))
        (mul _
          (add (mul (selection.ofRat 0) (selection.ofRat 1))
            (mul (selection.ofRat 1) (selection.ofRat 0))))))
      _
    rw [unit_square, unit_square_tangent, mul_one, mul_zero, add_zero]
    exact (jetBounds noise).2
  · refine Measure.ae_of_forall fun output => ?_
    show ∃ integral : selection.Carrier,
      HasRealIntegral
        ((Generated.ret (result := .real .all) value pure).interpretation.kernel
          (output.1, dualInput))
        ((Loss.identity context domain).toLossData.primalReadout dualInput) integral
    rw [Generated.ret_kernel]
    exact (IntegrableEnvelope.dirac _
      ((Loss.identity context domain).toLossData.primalReadout_measurable dualInput)).integral
  · refine Measure.ae_of_forall fun output => ?_
    show ∃ integral : selection.Carrier,
      HasRealIntegral
        ((Generated.ret (result := .real .all) value pure).interpretation.kernel
          (output.1, dualInput))
        ((Loss.identity context domain).toLossData.tangentReadout dualInput) integral
    rw [Generated.ret_kernel]
    exact (IntegrableEnvelope.dirac _
      ((Loss.identity context domain).toLossData.tangentReadout_measurable dualInput)).integral

end Integrability

end RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope
