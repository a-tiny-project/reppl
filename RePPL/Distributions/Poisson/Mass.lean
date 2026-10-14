import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ch.Stock
import RePPL.Distributions.Count
import Problib.Analysis.Count.Poisson
import Problib.Analysis.Gamma.Logarithm
import Trust.Claim

/-! # The Poisson mass

At a rate `λ` the Poisson law gives the count `k` the mass `λ^k e^(-λ) / k!`
(`Problib.Analysis.Count.Poisson.law`). It is the counting measure with that
density, so its mass certificate against the stock reference on `ℕ` holds by
definition (`massCertificate`), and the kernel from rates to counts is the
Poisson law at every rate (`kernel_apply`).

A model scores an observed count with the Church function `poissonLogMass`,
`k log λ - λ - lgamma(k + 1)`, or with its exponential `poissonMass`. The log
mass is the logarithm of the mass at every rate and count (`logMass_eval`),
because `lgamma(k + 1)` is `log k!` (`lgamma_nat`).

The block has no sampler: its loop needs the recursion line's `fix`. The kernel
here is the law alone, not the meaning of a program.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Poisson

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Logarithm
open Problib.Analysis.Real.SignedSeries (factorialTerm factorialTerm_factor factorialTerm_one_positive)

variable {context : Ctx} {environment : FirstOrderContext context}

/-! ### The mass as Church code -/

/-- The count at the head of the context plus one, as a positive: the shape
whose `lgamma` is `log k!`. -/
@[trust_claim] def shapeValue : (context, ℕ) ⊢ ℝ>0 :=
  .positiveAddNNReal (.positive ⟨1, by decide⟩) (.toNNReal (.natToReal (.var .head)))

/-- The Poisson log mass at a rate, read at the count at the head of the
context: `k log λ - λ - lgamma(k + 1)`. -/
@[trust_claim] def logMassValue (rate : context ⊢ ℝ>0) : (context, ℕ) ⊢ ℝ :=
  .realSub
    (.realSub (.realMul (.natToReal (.var .head)) (.logPositive (rate.weaken .nat)))
      (.positiveToReal (rate.weaken .nat)))
    (.lgamma shapeValue)

/-- The Poisson mass at a rate, the exponential of the log mass. -/
@[trust_claim] def massValue (rate : context ⊢ ℝ>0) : (context, ℕ) ⊢ ℝ≥0 :=
  .positiveToNNReal (.expPositive (logMassValue rate))

/-- The log mass value at a delivered rate, as a delivered value over the
count. -/
@[trust_claim] def logMass (rate : ChurchValue environment .positive) :
    ChurchValue (FirstOrderContext.cons .nat environment) .real where
  value := logMassValue rate.value
  evidence :=
    ⟨_, ValueMeasurable.realSub
      (ValueMeasurable.realSub
        (ValueMeasurable.realMul (ValueMeasurable.natToReal (ValueMeasurable.var _ .head))
          (ValueMeasurable.logPositive (rate.weaken .nat).evidence.measurable))
        (ValueMeasurable.positiveToReal (rate.weaken .nat).evidence.measurable))
      (ValueMeasurable.lgamma (ValueMeasurable.positiveAddNNReal (ValueMeasurable.positive _ _)
        (ValueMeasurable.toNNReal (ValueMeasurable.natToReal (ValueMeasurable.var _ .head)))))⟩

/-- The mass value at a delivered rate, as a delivered value over the count. -/
@[trust_claim] def mass (rate : ChurchValue environment .positive) :
    ChurchValue (FirstOrderContext.cons .nat environment) .nnreal where
  value := massValue rate.value
  evidence :=
    ⟨_, ValueMeasurable.positiveToNNReal (ValueMeasurable.expPositive (logMass rate).evidence.measurable)⟩

/-- The shape value is `k + 1`. -/
private theorem shape_eq (count : Nat) :
    add (selection.ofRat 1) (NNReal.toReal (NNReal.ofReal (selection.ofRat (count : Rat)))) =
      selection.ofRat ((count + 1 : Nat) : Rat) := by
  have nonnegative : le zero (selection.ofRat (count : Rat)) := by
    rw [← ofRat_zero]
    exact (ofRat_le_iff _ _).mpr (Rat.natCast_nonneg)
  rw [NNReal.toReal_ofReal nonnegative, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl,
    ofRat_add, add_comm]

/-- The log mass as a real expression, with the shape already read as `k + 1`. -/
private noncomputable def logMassReal (rate : Carrier) (count : Nat) : Carrier :=
  sub (sub (mul (selection.ofRat (count : Rat)) (logIntegral rate)) rate)
    (Problib.Analysis.lgamma (selection.ofRat ((count + 1 : Nat) : Rat)))

/-- The exponential of the log mass is the Poisson mass `λ^k e^(-λ) / k!`. -/
private theorem exp_logMassReal {rate : Carrier} (positive : lt zero rate) (count : Nat) :
    Problib.Analysis.exp (logMassReal rate count) =
      mul (factorialTerm rate count) (Problib.Analysis.exp (neg rate)) := by
  unfold logMassReal
  rw [Problib.Analysis.lgamma_nat, sub_eq_add_neg, sub_eq_add_neg, neg_neg,
    Problib.Analysis.exp_add, Problib.Analysis.exp_add,
    Problib.Analysis.exp_log _ (factorialTerm_one_positive count),
    ← Problib.Analysis.rpow_of_positive positive, Problib.Analysis.rpow_nat positive.1,
    factorialTerm_factor rate count, mul_comm _ (factorialTerm one count), ← mul_assoc]

/-- The log mass value reads `k log λ - λ - lgamma(k + 1)`. -/
private theorem logMass_eval_real (rate : ChurchValue environment .positive) (count : Nat)
    (input : Env base context) :
    (logMass rate).eval (count, input) = logMassReal (rate.eval input).val count := by
  have read : ∀ pure, Phrase.eval base (Phrase.weaken Ty.nat rate.value) pure (count, input) =
      rate.eval input := fun _ => rate.weaken_eval .nat count input
  simp only [logMass, logMassValue, shapeValue, ChurchValue.eval, Phrase.eval, read]
  show sub (sub (mul _ _) _) (Problib.Analysis.lgamma
    (add (selection.ofRat 1) (NNReal.toReal (NNReal.ofReal (selection.ofRat (count : Rat)))))) = _
  rw [shape_eq]
  rfl

/-- The log mass is the logarithm of Problib's Poisson mass at every rate and
count. -/
@[trust_claim] theorem logMass_eval (rate : ChurchValue environment .positive) (count : Nat)
    (input : Env base context) :
    (logMass rate).eval (count, input) =
      logIntegral (Problib.Analysis.Gamma.poissonMass (rate.eval input).val count).toReal := by
  rw [logMass_eval_real, Problib.Analysis.Gamma.poissonMass,
    ← exp_logMassReal (rate.eval input).property,
    NNReal.toReal_ofReal (Problib.Analysis.exp_positive _).1, Problib.Analysis.log_exp]

/-- The mass value is Problib's Poisson mass at every rate and count. -/
@[trust_claim] theorem mass_eval (rate : ChurchValue environment .positive) (count : Nat)
    (input : Env base context) :
    (mass rate).eval (count, input) =
      Problib.Analysis.Gamma.poissonMass (rate.eval input).val count := by
  apply NNReal.ext
  show Problib.Analysis.exp ((logMass rate).eval (count, input)) = _
  rw [logMass_eval_real, Problib.Analysis.Gamma.poissonMass,
    ← exp_logMassReal (rate.eval input).property,
    NNReal.toReal_ofReal (Problib.Analysis.exp_positive _).1]

/-- The single-rate environment. -/
theorem rateEnvironment : FirstOrderContext [.positive] := ⟨.positive, True.intro⟩

/-- The rate at the head of the single-rate environment. -/
def rateValue : ChurchValue rateEnvironment .positive := ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩

/-- The log mass as a Church function of a count and a rate, which a model
calls to score an observed count. -/
@[trust_claim] def poissonLogMass : Val [.nat, .positive] .real :=
  logMassValue (.var .head)

/-- The mass as a Church function of a count and a rate. -/
@[trust_claim] def poissonMass : Val [.nat, .positive] .nnreal :=
  massValue (.var .head)

/-- The Church log mass is the logarithm of the Poisson mass. -/
@[trust_claim] theorem poissonLogMass_eval (pure : Pure poissonLogMass) (rate : base.positive)
    (count : Nat) :
    poissonLogMass.eval base pure (count, rate, ()) =
      logIntegral (Problib.Analysis.Gamma.poissonMass rate.val count).toReal :=
  logMass_eval rateValue count (rate, ())

/-- The Church mass is the Poisson mass. -/
@[trust_claim] theorem poissonMass_eval (pure : Pure poissonMass) (rate : base.positive)
    (count : Nat) :
    poissonMass.eval base pure (count, rate, ()) =
      Problib.Analysis.Gamma.poissonMass rate.val count :=
  mass_eval rateValue count (rate, ())

/-! ### The law and its certificate -/

/-- The Poisson mass over a rate and a count, as an extended real. -/
noncomputable def density (rate : base.positive) (count : Nat) : ENNReal :=
  ENNReal.finite (Problib.Analysis.Gamma.poissonMass rate.val count)

/-- The mass is jointly measurable in the rate and the count: it is the
measurable Church mass at the rate. -/
@[trust_claim] theorem density_measurable :
    ENNRealMeasurable (Space.product FirstOrder.positive.space (Space.discrete Nat))
      (fun pair => density pair.1 pair.2) := by
  refine (congrArg (ENNRealMeasurable _) (funext fun pair => ?_)).mp
    (ennreal_of_nnreal_measurable (MeasurableMap.comp (mass rateValue).evidence.measurable
      (Space.pair_measurable (Space.second_measurable FirstOrder.positive.space (Space.discrete Nat))
        (Space.pair_measurable (Space.first_measurable FirstOrder.positive.space (Space.discrete Nat))
          (MeasurableMap.constant _ (Space.discrete Unit) ())))))
  exact congrArg ENNReal.finite (mass_eval rateValue pair.2 (pair.1, ()))

/-- The Poisson kernel from rates to counts: the stock counting reference with
the Poisson mass as its density. -/
@[trust_claim] noncomputable def kernel : Kernel FirstOrder.positive.space (Space.discrete Nat) :=
  Kernel.withDensity
    (Kernel.const FirstOrder.positive.space (Stock.discrete Enumeration.nat).measure)
    (Kernel.IsSFinite.const _ (Stock.discrete Enumeration.nat).finite)
    density density_measurable

/-- At every rate the kernel is Problib's Poisson law. -/
@[trust_claim] theorem kernel_apply (rate : base.positive) :
    kernel rate = Problib.Analysis.Count.Poisson.law rate.val := by
  show (Stock.discrete Enumeration.nat).measure.withDensity (density rate) = _
  rw [RePPL.Distributions.Count.counting_stock]
  rfl

/-- At every rate the kernel is a probability law. -/
@[trust_claim] theorem kernel_isProbability (rate : base.positive) :
    Measure.IsProbability (kernel rate) := by
  rw [kernel_apply]
  exact Problib.Analysis.Count.Poisson.law_isProbability rate.property.1

/-- The Poisson mass is the kernel's density against the stock counting
reference, by the kernel's construction. -/
@[trust_claim] noncomputable def massCertificate :
    Kernel.RadonNikodymDerivative kernel
      (Kernel.const FirstOrder.positive.space (Stock.discrete Enumeration.nat).measure) where
  density := density
  density_measurable := density_measurable
  reconstruct _ := rfl

end RePPL.Distributions.Poisson
