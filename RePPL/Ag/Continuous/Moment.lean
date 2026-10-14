import RePPL.Ag.Continuous.MonteCarlo
import RePPL.Ag.Weighted.Moment
import Trust.Claim

/-! Monte Carlo over a weighted sampler, with its second moment certified.

The Monte Carlo mean of a weighted reading `w f(x)` is mean-square consistent
when that reading has a finite second moment about its mean. For a sampler
properly weighted for a target, the mean is the target's integral `m` of `f`,
and the raw second moment is the sampler's second-moment measure `σ`
integrating `f²`, a real `q`. The centred second moment is then `q - m²`, so
the error over `n + 1` draws is `(q - m²) / (n + 1)`.

`weighted_finiteSecondMoment` turns a certified mean and a finite `q` into the
`FiniteSecondMoment` premise that `monte_carlo_meanSquareConsistent` names, and
the theorems after it read that bridge at an interpretation and at a weighted
sampler answer beside its second-moment answer. No convergence is proved here:
the error and its limit are `monte_carlo_mean_square_error` and
`reciprocalCount_mul_null`.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open RePPL.Ch RePPL.Ch.Semantics RePPL.Ag.Weighted
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction
open Problib.Inference

/-- A weighted kernel properly weighted for a target has, for a reading with
a certified mean `m` under the target and a finite raw second moment `q` under
its second-moment kernel, a finite second moment of the weighted reading about
`m`: the variance `q - m²`. The finiteness of `q` is the premise `finite`. -/
@[trust_claim] theorem weighted_finiteSecondMoment {α β : Type} {source : Space α}
    {result : Space β} {target : Kernel source result}
    {weighted : Kernel source (Space.product result weightSpace)}
    (properlyWeighted : ∀ input, ProperlyWeighted (target input) (weighted input))
    {reading : α → β → Carrier} {mean raw : α → Carrier}
    (meanIntegral : ∀ input, HasRealIntegral (target input) (reading input) (mean input))
    (finite : ∀ input, HasRealIntegral (secondMomentKernel weighted input)
      (fun value => Dedekind.mul (reading input value) (reading input value)) (raw input)) :
    FiniteSecondMoment weighted
      (fun input draw => Dedekind.mul (reading input draw.1) (NNReal.toReal draw.2)) mean
      (fun input => Dedekind.sub (raw input) (Dedekind.mul (mean input) (mean input))) := by
  intro input
  have square := finite input
  rw [secondMomentKernel_apply] at square
  exact (centered_of_secondMoment (properlyWeighted input) (meanIntegral input) square).congr
    fun _ => rfl

variable {context : Ctx} {ty : Ty} {environment : FirstOrderContext context}
  {result : FirstOrder ty}

/-- The centred square of the weighted integrand at a draw, written with the
integrand read at the draw's value. -/
private theorem weightedIntegrand_centred {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (input : Env base context) (mean : Carrier)
    (draw : ty.denote base × NNReal) :
    base.realMul
        (base.realSub (Dedekind.mul (integrand.eval base integrandPure (draw.1, input))
          (NNReal.toReal draw.2)) mean)
        (base.realSub (Dedekind.mul (integrand.eval base integrandPure (draw.1, input))
          (NNReal.toReal draw.2)) mean) =
      base.realMul
        (base.realSub ((weightedIntegrand integrand).eval base
          (weightedIntegrand_pure environment result integrandPure) (draw, input)) mean)
        (base.realSub ((weightedIntegrand integrand).eval base
          (weightedIntegrand_pure environment result integrandPure) (draw, input)) mean) := by
  rw [weightedIntegrand_eval integrandPure]

/-- The Monte Carlo mean of the weighted integrand over `count + 1` draws of a
sampler properly weighted for `target` at `input` has mean-square error
`(q - m²) / (count + 1)`, where `m` is the integrand's integral under the
target and `q` is the integral of its square under the sampler's second-moment
measure. -/
@[trust_claim] theorem weighted_mean_square_error (count : Nat)
    {program : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : Interpretation environment (.product result .nnreal) program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {target : Measure result.space} (properlyWeighted : ProperlyWeighted target (⟦sampler⟧ input))
    {mean raw : Carrier}
    (meanIntegral : HasRealIntegral target
      (fun value => integrand.eval base integrandPure (value, input)) mean)
    (finite : HasRealIntegral (secondMoment (⟦sampler⟧ input))
      (fun value => Dedekind.mul (integrand.eval base integrandPure (value, input))
        (integrand.eval base integrandPure (value, input))) raw) :
    HasRealIntegral ((drawsInterpretation (count + 1) sampler).meaning.kernel input)
      (fun table =>
        base.realMul
          (base.realSub ((monteCarloEstimate (count + 1) (weightedIntegrand integrand)).eval base
            (monteCarloEstimate_pure (count + 1) environment (.product result .nnreal)
              (weightedIntegrand_pure environment result integrandPure))
            (table, input)) mean)
          (base.realSub ((monteCarloEstimate (count + 1) (weightedIntegrand integrand)).eval base
            (monteCarloEstimate_pure (count + 1) environment (.product result .nnreal)
              (weightedIntegrand_pure environment result integrandPure))
            (table, input)) mean))
      (base.realMul (base.realLiteral (Shape.reciprocalCount [count + 1]).val)
        (Dedekind.sub raw (Dedekind.mul mean mean))) :=
  monte_carlo_mean_square_error count sampler
    (weightedIntegrand_pure environment result integrandPure) input
    ((properlyWeighted.hasRealIntegral meanIntegral).congr fun draw =>
      (weightedIntegrand_eval integrandPure _ draw input).symm)
    ((centered_of_secondMoment properlyWeighted meanIntegral finite).congr
      (weightedIntegrand_centred (environment := environment) (result := result) integrandPure input
        mean))

/-- The Monte Carlo mean of the weighted integrand is mean-square consistent
for the target's expectation of the integrand, at every input where the
sampler is properly weighted for the target and the integrand's square has a
finite integral under the sampler's second-moment measure. The premise
`FiniteSecondMoment` of `monte_carlo_meanSquareConsistent` is supplied by
`weighted_finiteSecondMoment`. -/
@[trust_claim] theorem weighted_monte_carlo_meanSquareConsistent
    {program : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : Interpretation environment (.product result .nnreal) program)
    {target : Kernel environment.space result.space}
    (properlyWeighted : ∀ input, ProperlyWeighted (target input) (⟦sampler⟧ input))
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {mean raw : Env base context → Carrier}
    (meanIntegral : ∀ input, HasRealIntegral (target input)
      (fun value => integrand.eval base integrandPure (value, input)) (mean input))
    (finite : ∀ input, HasRealIntegral (secondMoment (⟦sampler⟧ input))
      (fun value => Dedekind.mul (integrand.eval base integrandPure (value, input))
        (integrand.eval base integrandPure (value, input))) (raw input)) :
    MeanSquareConsistent (fun count => (drawsInterpretation (count + 1) sampler).meaning.kernel)
      (fun count input table =>
        (monteCarloEstimate (count + 1) (weightedIntegrand integrand)).eval base
          (monteCarloEstimate_pure (count + 1) environment (.product result .nnreal)
            (weightedIntegrand_pure environment result integrandPure))
          (table, input))
      mean :=
  have moment := weighted_finiteSecondMoment (weighted := ⟦sampler⟧) properlyWeighted meanIntegral
    fun input => by
      rw [secondMomentKernel_apply]
      exact finite input
  monte_carlo_meanSquareConsistent sampler
    (weightedIntegrand_pure environment result integrandPure)
    (fun input => ((properlyWeighted input).hasRealIntegral (meanIntegral input)).congr fun draw =>
      (weightedIntegrand_eval integrandPure _ draw input).symm)
    (fun input => (moment input).congr
      (weightedIntegrand_centred (environment := environment) (result := result) integrandPure input
        (mean input)))

/-! ### At a weighted sampler answer

The reading below is the answer-level form. The draws run the program the
weighted sampler answer delivers, precomposed with the parameter encoding. The
mean is read under the answer's target, and `q` under the witness of a
second-moment answer about that same delivered program. -/

variable {α : Type} {source : Space α} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}

/-- The answer-level error: over `count + 1` draws of the delivered sampler at
a parameter, the weighted Monte Carlo mean has mean-square error
`(q - m²) / (count + 1)`, with `m` read under the answer's target and `q`
under the second-moment answer's witness. -/
@[trust_claim] theorem answer_mean_square_error {grade : Grade} {target : Code context grade ty}
    (sampler : Answer (churchLawSubject context grade ty)
      ((weightedSamplerRequest
        (churchFamily source environment (.product result .nnreal) .prob encode
          measurable)).pullback (familyView source environment result encode measurable))
      target)
    (moment : ChurchSecondMomentAnswer source environment result encode measurable
      sampler.exhibit)
    (samplerMeaning : Interpretation environment (.product result .nnreal) sampler.exhibit)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (count : Nat)
    (parameter : α) {mean raw : Carrier}
    (meanIntegral : HasRealIntegral
      (familyView source environment result encode measurable sampler.target parameter)
      (fun value => integrand.eval base integrandPure (value, encode parameter)) mean)
    (finite : HasRealIntegral (momentLaw moment parameter)
      (fun value => Dedekind.mul (integrand.eval base integrandPure (value, encode parameter))
        (integrand.eval base integrandPure (value, encode parameter))) raw) :
    HasRealIntegral ((⟦drawsInterpretation (count + 1) samplerMeaning⟧.precomp encode measurable)
        parameter)
      (fun table =>
        base.realMul
          (base.realSub ((monteCarloEstimate (count + 1) (weightedIntegrand integrand)).eval base
            (monteCarloEstimate_pure (count + 1) environment (.product result .nnreal)
              (weightedIntegrand_pure environment result integrandPure))
            (table, encode parameter)) mean)
          (base.realSub ((monteCarloEstimate (count + 1) (weightedIntegrand integrand)).eval base
            (monteCarloEstimate_pure (count + 1) environment (.product result .nnreal)
              (weightedIntegrand_pure environment result integrandPure))
            (table, encode parameter)) mean))
      (base.realMul (base.realLiteral (Shape.reciprocalCount [count + 1]).val)
        (Dedekind.sub raw (Dedekind.mul mean mean))) := by
  rw [Kernel.precomp_apply]
  rw [moment_witness_apply moment samplerMeaning] at finite
  exact weighted_mean_square_error count samplerMeaning integrandPure (encode parameter)
    (answer_properlyWeighted_at sampler samplerMeaning parameter) meanIntegral finite

/-- The answer-level consistency: the weighted Monte Carlo mean over the
delivered sampler is mean-square consistent for the target's expectation,
given the mean under the answer's target and a finite `q` under the
second-moment answer's witness at every parameter. -/
@[trust_claim] theorem answer_meanSquareConsistent {grade : Grade}
    {target : Code context grade ty}
    (sampler : Answer (churchLawSubject context grade ty)
      ((weightedSamplerRequest
        (churchFamily source environment (.product result .nnreal) .prob encode
          measurable)).pullback (familyView source environment result encode measurable))
      target)
    (moment : ChurchSecondMomentAnswer source environment result encode measurable
      sampler.exhibit)
    (samplerMeaning : Interpretation environment (.product result .nnreal) sampler.exhibit)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) {mean raw : α → Carrier}
    (meanIntegral : ∀ parameter, HasRealIntegral
      (familyView source environment result encode measurable sampler.target parameter)
      (fun value => integrand.eval base integrandPure (value, encode parameter)) (mean parameter))
    (finite : ∀ parameter, HasRealIntegral (momentLaw moment parameter)
      (fun value => Dedekind.mul (integrand.eval base integrandPure (value, encode parameter))
        (integrand.eval base integrandPure (value, encode parameter))) (raw parameter)) :
    MeanSquareConsistent
      (fun count => ⟦drawsInterpretation (count + 1) samplerMeaning⟧.precomp encode measurable)
      (fun count parameter table =>
        (monteCarloEstimate (count + 1) (weightedIntegrand integrand)).eval base
          (monteCarloEstimate_pure (count + 1) environment (.product result .nnreal)
            (weightedIntegrand_pure environment result integrandPure))
          (table, encode parameter))
      mean :=
  fun parameter =>
    ⟨fun count => base.realMul (base.realLiteral (Shape.reciprocalCount [count + 1]).val)
        (Dedekind.sub (raw parameter) (Dedekind.mul (mean parameter) (mean parameter))),
      fun count => answer_mean_square_error sampler moment samplerMeaning integrandPure count
        parameter (meanIntegral parameter) (finite parameter),
      reciprocalCount_mul_null _⟩

end RePPL.Ag.Continuous
