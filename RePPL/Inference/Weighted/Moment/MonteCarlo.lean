module

public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Inference.Weighted.Moment
meta import Trust.Claim

@[expose] public section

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

namespace RePPL.Inference.Weighted.Moment.MonteCarlo

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Inference.Weighted.Request
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction
open Probability.Inference

/-- A weighted kernel properly weighted for a target has, for a reading with
a certified mean `m` under the target and a finite raw second moment `q` under
its second-moment kernel, a finite second moment of the weighted reading about
`m`: the variance `q - m²`. The finiteness of `q` is the premise `finite`. -/
@[trust_claim] theorem weighted_finiteSecondMoment {α β : Type} {source : Space α}
    {result : Space β} {target : Kernel source result}
    {weighted : Kernel source (Space.product result nonnegativeBorel)}
    (properlyWeighted : ∀ input, ProperlyWeighted (target input) (weighted input))
    {reading : α → β → Carrier} {mean raw : α → Carrier}
    (meanIntegral : ∀ input, HasRealIntegral (target input) (reading input) (mean input))
    (finite : ∀ input,
      HasRealIntegral (secondMomentKernel weighted input)
        (fun value => Dedekind.mul (reading input value) (reading input value)) (raw input)) :
    Exact.Forms.MonteCarlo.FiniteSecondMoment weighted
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
    base.mul
        (base.sub
          (Dedekind.mul (integrand.eval base integrandPure (draw.1, input)).val
            (NNReal.toReal draw.2))
          mean)
        (base.sub
          (Dedekind.mul (integrand.eval base integrandPure (draw.1, input)).val
            (NNReal.toReal draw.2))
          mean) =
      base.mul
        (base.sub
          ((Exact.Forms.MonteCarlo.weightedIntegrand integrand).eval base
            (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure)
            (draw, input)).val
          mean)
        (base.sub
          ((Exact.Forms.MonteCarlo.weightedIntegrand integrand).eval base
            (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure)
            (draw, input)).val
          mean) := by
  rw [Exact.Forms.MonteCarlo.weightedIntegrand_eval integrandPure]

/-- The Monte Carlo mean of the weighted integrand over `count + 1` draws of a
sampler properly weighted for `target` at `input` has mean-square error
`(q - m²) / (count + 1)`, where `m` is the integrand's integral under the
target and `q` is the integral of its square under the sampler's second-moment
measure. -/
@[trust_claim] theorem weighted_mean_square_error (count : Nat)
    {program : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {target : Measure result.space}
    (properlyWeighted : ProperlyWeighted target ((sampler.kernel) input)) {mean raw : Carrier}
    (meanIntegral : HasRealIntegral target
      (fun value => (integrand.eval base integrandPure (value, input)).val) mean)
    (finite : HasRealIntegral (secondMoment ((sampler.kernel) input))
      (fun value =>
        Dedekind.mul ((integrand.eval base integrandPure (value, input)).val)
          ((integrand.eval base integrandPure (value, input)).val))
      raw) :
    HasRealIntegral ((Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).kernel input)
      (fun table =>
        base.mul
          (base.sub
            ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
                (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
              base
              (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
                (.product result (.real .nonneg))
                (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
              (table, input)).val
            mean)
          (base.sub
            ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
                (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
              base
              (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
                (.product result (.real .nonneg))
                (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
              (table, input)).val
            mean))
      (base.mul (base.rat (Shape.reciprocalCount [count + 1]))
        (Dedekind.sub raw (Dedekind.mul mean mean))) :=
  Exact.Forms.MonteCarlo.monte_carlo_mean_square_error count sampler
    (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure) input
    ((properlyWeighted.hasRealIntegral meanIntegral).congr fun draw =>
      (Exact.Forms.MonteCarlo.weightedIntegrand_eval integrandPure _ (draw.1, draw.2)
        input).symm)
    ((centered_of_secondMoment properlyWeighted meanIntegral finite).congr fun draw =>
      weightedIntegrand_centred (environment := environment) (result := result) integrandPure input
        mean (draw.1, draw.2))

/-- The Monte Carlo mean of the weighted integrand is mean-square consistent
for the target's expectation of the integrand, at every input where the
sampler is properly weighted for the target and the integrand's square has a
finite integral under the sampler's second-moment measure. The premise
`FiniteSecondMoment` of `monte_carlo_meanSquareConsistent` is supplied by
`weighted_finiteSecondMoment`. -/
@[trust_claim] theorem weighted_monte_carlo_meanSquareConsistent
    {program : context ⊢ Prob (ty × ℝ≥0)}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) program)
    {target : Kernel environment.space result.space}
    (properlyWeighted : ∀ input, ProperlyWeighted (target input) ((sampler.kernel) input))
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {mean raw : Env base context → Carrier}
    (meanIntegral : ∀ input,
      HasRealIntegral (target input)
        (fun value => (integrand.eval base integrandPure (value, input)).val) (mean input))
    (finite : ∀ input,
      HasRealIntegral (secondMoment ((sampler.kernel) input))
        (fun value =>
          Dedekind.mul ((integrand.eval base integrandPure (value, input)).val)
            ((integrand.eval base integrandPure (value, input)).val))
        (raw input)) :
    Exact.Forms.MonteCarlo.MeanSquareConsistent
      (fun count => (Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) sampler).kernel)
      (fun count input table =>
        ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
            (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
          base
          (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
            (.product result (.real .nonneg))
            (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
          (table, input)).val)
      mean :=
  have moment :=
    weighted_finiteSecondMoment (weighted := sampler.kernel) properlyWeighted meanIntegral
      fun input => by
        rw [secondMomentKernel_apply]
        exact finite input
  Exact.Forms.MonteCarlo.monte_carlo_meanSquareConsistent sampler
    (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure)
    (fun input =>
      ((properlyWeighted input).hasRealIntegral (meanIntegral input)).congr fun draw =>
        (Exact.Forms.MonteCarlo.weightedIntegrand_eval integrandPure _ (draw.1, draw.2)
          input).symm)
    (fun input =>
      (moment input).congr fun draw =>
        weightedIntegrand_centred (environment := environment) (result := result) integrandPure
          input (mean input) (draw.1, draw.2))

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
    (sampler : Core.Law.LawAnswer
      ((weightedSamplerRequest (Exact.Tools.churchWeightedFamily source environment result encode
          measurable)).pullback
        (Exact.Plan.familyView source environment result encode measurable))
      target)
    (moment : ChurchSecondMomentAnswer source environment result encode measurable sampler.exhibit)
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) sampler.exhibit)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (count : Nat) (parameter : α)
    {mean raw : Carrier}
    (meanIntegral : HasRealIntegral
      (Exact.Plan.familyView source environment result encode measurable sampler.target
        parameter)
      (fun value => (integrand.eval base integrandPure (value, encode parameter)).val) mean)
    (finite : HasRealIntegral (momentLaw moment parameter)
      (fun value =>
        Dedekind.mul ((integrand.eval base integrandPure (value, encode parameter)).val)
          ((integrand.eval base integrandPure (value, encode parameter)).val))
      raw) :
    HasRealIntegral
      (((Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) samplerMeaning).kernel.precomp encode
          measurable)
        parameter)
      (fun table =>
        base.mul
          (base.sub
            ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
                (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
              base
              (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
                (.product result (.real .nonneg))
                (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
              (table, encode parameter)).val
            mean)
          (base.sub
            ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
                (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
              base
              (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
                (.product result (.real .nonneg))
                (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
              (table, encode parameter)).val
            mean))
      (base.mul (base.rat (Shape.reciprocalCount [count + 1]))
        (Dedekind.sub raw (Dedekind.mul mean mean))) := by
  rw [Kernel.precomp_apply]
  rw [moment_witness_reading_apply moment samplerMeaning parameter] at finite
  exact weighted_mean_square_error count samplerMeaning integrandPure (encode parameter)
    (answer_properlyWeighted_reading_at sampler samplerMeaning parameter) meanIntegral finite

/-- The answer-level consistency: the weighted Monte Carlo mean over the
delivered sampler is mean-square consistent for the target's expectation,
given the mean under the answer's target and a finite `q` under the
second-moment answer's witness at every parameter. -/
@[trust_claim] theorem answer_meanSquareConsistent {grade : Grade} {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer
      ((weightedSamplerRequest (Exact.Tools.churchWeightedFamily source environment result encode
          measurable)).pullback
        (Exact.Plan.familyView source environment result encode measurable))
      target)
    (moment : ChurchSecondMomentAnswer source environment result encode measurable sampler.exhibit)
    (samplerMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) sampler.exhibit)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) {mean raw : α → Carrier}
    (meanIntegral : ∀ parameter,
      HasRealIntegral
        (Exact.Plan.familyView source environment result encode measurable sampler.target
          parameter)
        (fun value => (integrand.eval base integrandPure (value, encode parameter)).val)
        (mean parameter))
    (finite : ∀ parameter,
      HasRealIntegral (momentLaw moment parameter)
        (fun value =>
          Dedekind.mul ((integrand.eval base integrandPure (value, encode parameter)).val)
            ((integrand.eval base integrandPure (value, encode parameter)).val))
        (raw parameter)) :
    Exact.Forms.MonteCarlo.MeanSquareConsistent
      (fun count =>
        (Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) samplerMeaning).kernel.precomp encode
          measurable)
      (fun count parameter table =>
        ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
            (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
          base
          (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
            (.product result (.real .nonneg))
            (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
          (table, encode parameter)).val)
      mean :=
  fun parameter =>
    ⟨fun count =>
        base.mul (base.rat (Shape.reciprocalCount [count + 1]))
          (Dedekind.sub (raw parameter) (Dedekind.mul (mean parameter) (mean parameter))),
      fun count =>
        answer_mean_square_error sampler moment samplerMeaning integrandPure count parameter
          (meanIntegral parameter) (finite parameter),
      Exact.Forms.MonteCarlo.reciprocalCount_mul_null _⟩

/-! ### Finite moment answers

These answers ask the existing signed-integral request about the actual
weighted sampler or its independent draw program. The target model alone does
not determine either moment. The supplied realizer selects the representation
of the finite value, separately from its integral certificate.
-/

/-- The variance of a delivered weighted reading, as a finite signed-integral
answer about that sampler's source. -/
@[macro_inline, trust_claim] def varianceAnswer {grade : Grade} {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer
      ((weightedSamplerRequest (Exact.Tools.churchWeightedFamily source environment result encode
          measurable)).pullback
        (Exact.Plan.familyView source environment result encode measurable))
      target)
    (moment : ChurchSecondMomentAnswer source environment result encode measurable sampler.exhibit)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) sampler.exhibit)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) {mean raw : α → Carrier}
    (meanIntegral : ∀ parameter,
      HasRealIntegral
        (Exact.Plan.familyView source environment result encode measurable sampler.target
          parameter)
        (fun value => (integrand.eval base integrandPure (value, encode parameter)).val)
        (mean parameter))
    (finite : ∀ parameter,
      HasRealIntegral (momentLaw moment parameter)
        (fun value =>
          Dedekind.mul ((integrand.eval base integrandPure (value, encode parameter)).val)
            ((integrand.eval base integrandPure (value, encode parameter)).val))
        (raw parameter))
    {delivery : Core.Request.Interface (α → Carrier)}
    (implementation : Core.Request.Realizer delivery (fun parameter =>
      Dedekind.sub (raw parameter) (Dedekind.mul (mean parameter) (mean parameter)))) :
    Core.Law.LawAnswer
      ((Exact.Requests.realIntegralRequest delivery fun parameter draw =>
          let error := Dedekind.sub
            ((Exact.Forms.MonteCarlo.weightedIntegrand integrand).eval base
              (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure)
              (draw, encode parameter)).val
            (mean parameter)
          Dedekind.mul error error).pullback (Exact.Plan.familyView source environment
            (.product result (.real .nonneg)) encode measurable)) sampler.exhibit where
  exhibit := implementation.exhibit
  holds := by
    refine Exact.Plan.law_view_of meaning ⟨_, ?_, implementation.realization⟩
    intro parameter
    rw [Kernel.precomp_apply]
    have rawIntegral := finite parameter
    rw [moment_witness_reading_apply moment meaning parameter] at rawIntegral
    exact (centered_of_secondMoment (answer_properlyWeighted_reading_at sampler meaning parameter)
        (meanIntegral parameter) rawIntegral).congr
      fun draw =>
        weightedIntegrand_centred (environment := environment) (result := result) integrandPure
          (encode parameter) (mean parameter) (draw.1, draw.2)

/-- The finite-count MSE as an integral answer about the iid draw program.
The count is positive by construction, and the same delivered sampler and
moment companion supply the existing error theorem. -/
@[macro_inline, trust_claim] def meanSquareErrorAnswer {grade : Grade}
    {target : Code context grade ty}
    (sampler : Core.Law.LawAnswer
      ((weightedSamplerRequest (Exact.Tools.churchWeightedFamily source environment result encode
          measurable)).pullback
        (Exact.Plan.familyView source environment result encode measurable))
      target)
    (moment : ChurchSecondMomentAnswer source environment result encode measurable sampler.exhibit)
    (meaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) sampler.exhibit)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (count : Nat)
    {mean raw : α → Carrier}
    (meanIntegral : ∀ parameter,
      HasRealIntegral
        (Exact.Plan.familyView source environment result encode measurable sampler.target
          parameter)
        (fun value => (integrand.eval base integrandPure (value, encode parameter)).val)
        (mean parameter))
    (finite : ∀ parameter,
      HasRealIntegral (momentLaw moment parameter)
        (fun value =>
          Dedekind.mul ((integrand.eval base integrandPure (value, encode parameter)).val)
            ((integrand.eval base integrandPure (value, encode parameter)).val))
        (raw parameter))
    {delivery : Core.Request.Interface (α → Carrier)}
    (implementation : Core.Request.Realizer delivery (fun parameter =>
      base.mul (base.rat (Shape.reciprocalCount [count + 1]))
        (Dedekind.sub (raw parameter) (Dedekind.mul (mean parameter) (mean parameter))))) :
    Core.Answer
      (Core.Law.churchLawSubject context .prob (.tensor [count + 1] (.product ty (.real .nonneg))))
      ((Exact.Requests.realIntegralRequest delivery fun parameter table =>
          let error := base.sub
            ((Exact.Forms.MonteCarlo.monteCarloEstimate (count + 1)
                (Exact.Forms.MonteCarlo.weightedIntegrand integrand)).eval
              base
              (Exact.Forms.MonteCarlo.monteCarloEstimate_pure (count + 1) environment
                (.product result (.real .nonneg))
                (Exact.Forms.MonteCarlo.weightedIntegrand_pure environment result integrandPure))
              (table, encode parameter)).val
            (mean parameter)
          base.mul error error).pullback (Exact.Plan.familyView source environment
            (.tensor [count + 1] (.product result (.real .nonneg))) encode measurable))
      (Exact.Forms.MonteCarlo.monteCarloDraws (count + 1) sampler.exhibit) where
  exhibit := implementation.exhibit
  holds := by
    exact Exact.Plan.law_view_of (Exact.Forms.MonteCarlo.drawsFirstOrder (count + 1) meaning)
      ⟨_,
        fun parameter =>
          answer_mean_square_error sampler moment meaning integrandPure count parameter
            (meanIntegral parameter) (finite parameter),
        implementation.realization⟩

end RePPL.Inference.Weighted.Moment.MonteCarlo
