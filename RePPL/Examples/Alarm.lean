import RePPL.Ag.Family
import RePPL.Ag.Sampling.Boolean
import RePPL.Ch.Surface
import RePPL.Ag.Derive
import Trust.Claim

/-! Parameterized Alarm models and a reusable runtime expectation function.
Model construction specializes host parameters into Church literals. The
runtime function instead keeps its prior argument as a Church lambda binder.
Its source-family certificate applies only on the stated admissible domain.
-/

set_option autoImplicit false

namespace RePPL.Examples.Alarm

open Ch Ag Problib.Probability

structure Parameters where
  prior : IntervalLiteral
  hit : NNRat
  falseAlarm : NNRat

def Parameters.falseWeight (parameters : Parameters) : NNRat :=
  Finite.IntervalLiteral.complement parameters.prior * parameters.falseAlarm

def Parameters.trueWeight (parameters : Parameters) : NNRat :=
  parameters.prior.value * parameters.hit

def Parameters.normalizer (parameters : Parameters) : NNRat :=
  parameters.falseWeight + parameters.trueWeight

/-- Exactly the domain on which posterior normalization is defined. -/
def Valid (parameters : Parameters) : Prop := parameters.normalizer ≠ 0

section Model

variable (parameters : Parameters)

/-- `Code.flip` written out rather than the prelude's `bernoulli`, which builds
the same tree by `rfl` but doubles the time `derive` spends on the call's
substitution. -/
ch def prior : Prob 𝔹 := do
  let draw ← uniform
  return draw < parameters.prior

/-- Host parameters become literals at construction, before any draw runs. -/
ch def model : Measure 𝔹 := do
  let fault ← prior parameters
  score (if fault then parameters.hit else parameters.falseAlarm)
  return fault

ch def posterior : Prob 𝔹 := normalize (model parameters)

end Model

def measure (parameters : Parameters) : FiniteMeasure Bool :=
  ⟨[(false, parameters.falseWeight), (true, parameters.trueWeight)]⟩

/-- The term evaluator's table of the model is the host measure, read as
terms. Its weights are products of the parameter literals. -/
@[trust_claim] theorem model_out (parameters : Parameters) :
    Finite.RationalOut (model parameters) () (measure parameters) := by
  change some (Finite.Table.ofFinite ⟨[
    (false, Finite.IntervalLiteral.complement parameters.prior * ((parameters.falseAlarm * 1) * 1)),
    (true, parameters.prior.value * ((parameters.hit * 1) * 1))]⟩ : Finite.Table Bool) = _
  simp only [NNRat.mul_one]
  rfl

/-- Reflection is symbolic in all three host parameters. -/
def table (parameters : Parameters) : FiniteTable (model parameters) := by derive

@[trust_claim] theorem table_measure (parameters : Parameters) :
    (table parameters).val = Finite.Table.ofFinite (measure parameters) :=
  Option.some.inj ((table parameters).property.symm.trans (model_out parameters))

@[trust_claim] theorem measure_total (parameters : Parameters) : (measure parameters).total = parameters.normalizer := by
  change parameters.falseWeight + (parameters.trueWeight + 0) = parameters.normalizer
  rw [NNRat.add_zero]
  rfl

/-- The mass, read from the evaluator's table, which is symbolic in the
parameters. -/
def mass (parameters : Parameters) : MassAnswer (model parameters) :=
  MassAnswer.ofIntegral
    ((FiniteRepresentation.ofOut (model_out parameters)).integrate (.one _))

def normalized (parameters : Parameters) (valid : Valid parameters) : FinitePMF Bool :=
  FinitePMF.normalize (measure parameters) (by intro zero; exact valid ((measure_total parameters).symm.trans zero))

@[trust_claim] theorem posterior_out (parameters : Parameters) (valid : Valid parameters) :
    Finite.RationalOut (posterior parameters) () (normalized parameters valid).measure :=
  Finite.RationalOut.normalize (model_out parameters)
    (by intro zero; exact valid ((measure_total parameters).symm.trans zero))

def posteriorTable (parameters : Parameters) (valid : Valid parameters) :
    FiniteTable (posterior parameters) :=
  ⟨_, posterior_out parameters valid⟩

/-- On the valid domain the model's table has a total the evaluator decides
positive, so the posterior's normalization is ready. -/
@[trust_claim] theorem table_positive (parameters : Parameters) (valid : Valid parameters) :
    (table parameters).val.total.positive? = some true := by
  rw [table_measure, Finite.Table.total_ofFinite]
  exact Finite.NNTerm.positive?_ofNNRat fun zero =>
    valid ((measure_total parameters).symm.trans zero)

/-- On the valid domain the posterior has an interpretation: the model's,
normalized. -/
@[trust_claim] theorem posterior_interpreted (parameters : Parameters) (valid : Valid parameters)
    {resultType : Semantics.FirstOrder (ty% 𝔹)} :
    Nonempty (Semantics.Interpretation Semantics.FirstOrderContext.nil resultType
      (posterior parameters)) :=
  ⟨(Semantics.Interpretation.ofBuildable Semantics.FirstOrderContext.nil resultType
    (model parameters)).normalize
      (FiniteTable.normalizeReady _ (table parameters) (table_positive parameters valid))⟩

def expectation (parameters : Parameters) (valid : Valid parameters) :
    IntegralAnswer (posterior parameters) (.bool fun fault => if fault then 1 else 0) :=
  (FiniteRepresentation.ofOut (posterior_out parameters valid)).integrateWith
    (.bool fun fault => if fault then 1 else 0) (posterior_interpreted parameters valid)

/-- Explicit one-threshold sampling preserves a common Uniform convention across parameters. -/
def sampler (parameters : Parameters) (valid : Valid parameters) : SamplerAnswer (model parameters) :=
  finiteBoolSampler (model parameters) (table parameters)
    (by rw [table_measure]; exact Finite.Table.rational?_ofFinite _)
    (fun zero => valid ((measure_total parameters).symm.trans zero))

@[trust_claim] theorem posterior_expectation (parameters : Parameters) (valid : Valid parameters) :
    (((normalized parameters valid).measure.integral
      (fun (fault : Bool) => if fault then 1 else 0)) : Rat) =
      (parameters.trueWeight : Rat) / (parameters.normalizer : Rat) := by
  rw [normalized, FinitePMF.normalize, FiniteMeasure.integral_scale]
  change ((NNRat.inverse (measure parameters).total _ *
    (parameters.falseWeight * 0 + (parameters.trueWeight * 1 + 0)) : NNRat) : Rat) = _
  simp only [NNRat.mul_zero, NNRat.mul_one, NNRat.add_zero, NNRat.zero_add,
    NNRat.val_mul, NNRat.val_inverse, measure_total, Rat.div_def, Rat.mul_comm]

/-- The rational a prior term names, where it is a rational literal. -/
def priorValue : Finite.Term → Rat
  | .rat value => value
  | _ => 0

/-- A runtime prior must be a rational literal, since the model draws its fault
with a literal threshold, that is a probability and leaves positive
observation mass. This domain is retained in the family answer and is not a
differentiation claim. -/
def AdmissiblePrior (hit falseAlarm : NNRat) (value : Finite.Term) : Prop :=
  value = .rat (priorValue value) ∧ 0 ≤ priorValue value ∧ priorValue value ≤ 1 ∧
    (1 - priorValue value) * (falseAlarm : Rat) + priorValue value * (hit : Rat) ≠ 0

def atPrior (hit falseAlarm : NNRat) (point : { value // AdmissiblePrior hit falseAlarm value }) :
    Parameters :=
  ⟨⟨⟨priorValue point.val, point.property.2.1⟩, point.property.2.2.1⟩, hit, falseAlarm⟩

@[trust_claim] theorem atPrior_valid (hit falseAlarm : NNRat)
    (point : { value // AdmissiblePrior hit falseAlarm value }) : Valid (atPrior hit falseAlarm point) := by
  intro zero
  apply point.property.2.2.2
  exact congrArg NNRat.val zero

/-- The total runtime formula, on terms. Its posterior interpretation requires
AdmissiblePrior. -/
def probability (hit falseAlarm : NNRat) (value : Finite.Term) : Finite.Term :=
  Finite.Term.quotient (Finite.Term.product value (.rat hit))
    (Finite.Term.sum
      (Finite.Term.product (Finite.Term.difference (.rat 1) value) (.rat falseAlarm))
      (Finite.Term.product value (.rat hit)))

section Code

variable (hit falseAlarm : NNRat)

/-- One Church function, compiled once and applied at many prior probabilities. -/
ch def probabilityCode : ℝ → ℝ :=
  fun (p : ℝ) => p * (hit : Rat) / ((1 - p) * (falseAlarm : Rat) + p * (hit : Rat))

end Code

@[trust_claim] def probabilityRealizer (hit falseAlarm : NNRat) :
    Realizer (finiteFunctionInterface (ty% ℝ) (ty% ℝ)) (probability hit falseAlarm) :=
  ⟨⟨probabilityCode hit falseAlarm, rfl⟩, by intro point; rfl⟩

/-- At an admissible prior the runtime formula names the posterior's
expectation. -/
@[trust_claim] theorem probability_expectation (hit falseAlarm : NNRat)
    (point : { value // AdmissiblePrior hit falseAlarm value }) :
    (probability hit falseAlarm point.val).denote =
      ((Finite.Table.ofFinite (normalized (atPrior hit falseAlarm point)
        (atPrior_valid hit falseAlarm point)).measure).integral
          fun (fault : Bool) => .ofNNRat (if fault then 1 else 0)).val.denote := by
  rw [Finite.Table.integral_ofFinite]
  have literal : point.val = .rat (priorValue point.val) := point.property.1
  rw [literal]
  exact congrArg (fun value => (Finite.Term.rat value).denote)
    (posterior_expectation (atPrior hit falseAlarm point) (atPrior_valid hit falseAlarm point)).symm

/-- The compiled function answers the source-family expectation request uniformly. -/
@[trust_claim] def runtimeExpectation (hit falseAlarm : NNRat) :
    IntegralFamilyAnswer (ty% ℝ) (AdmissiblePrior hit falseAlarm)
      (fun point => posterior (atPrior hit falseAlarm point))
      (fun _ (fault : Bool) => .ofNNRat (if fault then 1 else 0)) :=
  finiteIntegralFamily .real (AdmissiblePrior hit falseAlarm)
    (fun point => posterior (atPrior hit falseAlarm point))
    (fun point => Finite.Table.ofFinite
      (normalized (atPrior hit falseAlarm point) (atPrior_valid hit falseAlarm point)).measure)
    (fun point => posterior_out (atPrior hit falseAlarm point) (atPrior_valid hit falseAlarm point))
    (fun _ (fault : Bool) => .ofNNRat (if fault then 1 else 0))
    (probability hit falseAlarm)
    (probability_expectation hit falseAlarm)
    (probabilityRealizer hit falseAlarm)

end RePPL.Examples.Alarm
