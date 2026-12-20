module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Density.Request
public import RePPL.Inference.Exact.Deterministic
public import RePPL.Distributions.Count
public import Probability.Analysis.Count.Poisson
public import Probability.Analysis.Gamma.Logarithm
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Poisson mass

At a rate `λ` the Poisson law gives the count `k` the mass `λ^k e^(-λ) / k!`
(`Probability.Analysis.Count.Poisson.law`). It is the counting measure with that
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

namespace RePPL.Inference.Density.Distributions.Poisson

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Countable RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Exact.Plan
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm
open Probability.Analysis.Real.SignedSeries (factorialTerm factorialTerm_factor factorialTerm_one_positive)

variable {context : Ctx} {environment : FirstOrderContext context}

/-! ### The mass as Church code -/

/-- The count at the head of the context plus one, as a positive: the shape
whose `lgamma` is `log k!`. -/
@[trust_claim] def shapeValue : (context, ℕ) ⊢ ℝ>0 :=
  ch% count ⊢ (1 : ℝ>0) + toNNReal (toReal count)

/-- The Poisson log mass at a rate, read at the count at the head of the
context: `k log λ - λ - lgamma(k + 1)`. -/
@[trust_claim] def logMassValue (rate : context ⊢ ℝ>0) : (context, ℕ) ⊢ ℝ :=
  ch% count ⊢ (toReal count * log rate - toReal rate) - lgamma shapeValue

/-- The Poisson mass at a rate, the exponential of the log mass. -/
@[trust_claim] def massValue (rate : context ⊢ ℝ>0) : (context, ℕ) ⊢ ℝ≥0 :=
  ch% toNNReal (exp (logMassValue rate) : ℝ>0)

/-- The log mass value at a delivered rate, as a delivered value over the
count. -/
@[trust_claim] def logMass (rate : ChurchValue environment (.real .positive)) :
    ChurchValue (FirstOrderContext.cons .nat environment) (.real .all) where
  value := logMassValue rate.value
  evidence :=
    ⟨_,
      ValueMeasurable.binary .sub
        (ValueMeasurable.binary .sub
          (ValueMeasurable.binary (.mul rfl)
            (ValueMeasurable.unary .natToReal (ValueMeasurable.var _ .head))
            (ValueMeasurable.unary .log (rate.weaken .nat).evidence.measurable))
          (ValueMeasurable.unary (.widen (e := .all) rfl) (rate.weaken .nat).evidence.measurable))
        (ValueMeasurable.unary .lgamma
          (ValueMeasurable.binary (.add rfl) (ValueMeasurable.literal _ (.real .positive) ⟨1, rfl⟩)
            (ValueMeasurable.unary .clamp
              (ValueMeasurable.unary .natToReal (ValueMeasurable.var _ .head)))))⟩

/-- The mass value at a delivered rate, as a delivered value over the count. -/
@[trust_claim] def mass (rate : ChurchValue environment (.real .positive)) :
    ChurchValue (FirstOrderContext.cons .nat environment) (.real .nonneg) where
  value := massValue rate.value
  evidence :=
    ⟨_,
      ValueMeasurable.unary (.widen rfl)
        (ValueMeasurable.unary .exp (logMass rate).evidence.measurable)⟩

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
    (Probability.Analysis.lgamma (selection.ofRat ((count + 1 : Nat) : Rat)))

/-- The exponential of the log mass is the Poisson mass `λ^k e^(-λ) / k!`. -/
private theorem exp_logMassReal {rate : Carrier} (positive : lt zero rate) (count : Nat) :
    Probability.Analysis.exp (logMassReal rate count) =
      mul (factorialTerm rate count) (Probability.Analysis.exp (neg rate)) := by
  unfold logMassReal
  rw [Probability.Analysis.lgamma_nat, sub_eq_add_neg, sub_eq_add_neg, neg_neg,
    Probability.Analysis.exp_add, Probability.Analysis.exp_add,
    Probability.Analysis.exp_log _ (factorialTerm_one_positive count),
    ← Probability.Analysis.rpow_of_positive positive, Probability.Analysis.rpow_nat positive.1,
    factorialTerm_factor rate count, mul_comm _ (factorialTerm one count), ← mul_assoc]

/-- The log mass value reads `k log λ - λ - lgamma(k + 1)`. -/
private theorem logMass_eval_real (rate : ChurchValue environment (.real .positive)) (count : Nat)
    (input : Env base context) :
    ((logMass rate).eval (count, input)).val = logMassReal (rate.eval input).val count := by
  have read : ∀ pure,
      Phrase.eval base (Phrase.weaken Ty.nat rate.value) pure (count, input) =
        rate.eval input := fun _ => rate.weaken_eval .nat count input
  simp only [logMass, logMassValue, shapeValue, ChurchValue.eval, phrase_eval, read,
    LiteralForm.denote]
  show sub (sub (mul _ _) _)
      (Probability.Analysis.lgamma
        (add (selection.ofRat 1) (NNReal.toReal (NNReal.ofReal (selection.ofRat (count : Rat)))))) =
    _
  rw [shape_eq]
  rfl

/-- The log mass is the logarithm of Probability's Poisson mass at every rate and
count. -/
@[trust_claim] theorem logMass_eval (rate : ChurchValue environment (.real .positive)) (count : Nat)
    (input : Env base context) :
    ((logMass rate).eval (count, input)).val =
      logIntegral (Probability.Analysis.Gamma.poissonMass (rate.eval input).val count).toReal := by
  rw [logMass_eval_real, Probability.Analysis.Gamma.poissonMass,
    ← exp_logMassReal (rate.eval input).property,
    NNReal.toReal_ofReal (Probability.Analysis.exp_positive _).1, Probability.Analysis.log_exp]

/-- The mass value is Probability's Poisson mass at every rate and count. -/
@[trust_claim] theorem mass_eval (rate : ChurchValue environment (.real .positive)) (count : Nat)
    (input : Env base context) :
    (mass rate).eval (count, input) =
      Probability.Analysis.Gamma.poissonMass (rate.eval input).val count := by
  apply NNReal.ext
  rw [ChurchValue.eval.eq_1 (mass rate)]
  simp only [mass, massValue, phrase_eval]
  show Probability.Analysis.exp ((logMass rate).eval (count, input)).val = _
  rw [logMass_eval_real, Probability.Analysis.Gamma.poissonMass,
    ← exp_logMassReal (rate.eval input).property,
    NNReal.toReal_ofReal (Probability.Analysis.exp_positive _).1]

/-- The single-rate environment. -/
theorem rateEnvironment : FirstOrderContext [.real .positive] := ⟨.real .positive, True.intro⟩

/-- The rate at the head of the single-rate environment. -/
def rateValue : ChurchValue rateEnvironment (.real .positive) :=
  ⟨ch% rate ⊢ rate, ⟨rfl, ValueMeasurable.var _ _⟩⟩

/-- The log mass as a Church function of a count and a rate, which a model
calls to score an observed count. -/
@[trust_claim] def poissonLogMass : Val [.nat, .real .positive] (.real .all) :=
  logMassValue (ch% rate ⊢ rate)

/-- The mass as a Church function of a count and a rate. -/
@[trust_claim] def poissonMass : Val [.nat, .real .positive] (.real .nonneg) :=
  massValue (ch% rate ⊢ rate)

/-- The Church log mass is the logarithm of the Poisson mass. -/
@[trust_claim] theorem poissonLogMass_eval (pure : Pure poissonLogMass)
    (rate : base.Refined .positive) (count : Nat) :
    (poissonLogMass.eval base pure (count, rate, ())).val =
      logIntegral (Probability.Analysis.Gamma.poissonMass rate.val count).toReal := by
  have law := logMass_eval rateValue count (rate, ())
  simp only [ChurchValue.eval, rateValue, phrase_eval, Var.get] at law
  exact law

/-- The Church mass is the Poisson mass. -/
@[trust_claim] theorem poissonMass_eval (pure : Pure poissonMass) (rate : base.Refined .positive)
    (count : Nat) :
    poissonMass.eval base pure (count, rate, ()) =
      Probability.Analysis.Gamma.poissonMass rate.val count := by
  have law := mass_eval rateValue count (rate, ())
  simp only [ChurchValue.eval, rateValue, phrase_eval, Var.get] at law
  exact law

/-! ### The law and its certificate -/

/-- The Poisson mass over a rate and a count, as an extended real. -/
noncomputable def density (rate : base.Refined .positive) (count : Nat) : ENNReal :=
  ENNReal.finite (Probability.Analysis.Gamma.poissonMass rate.val count)

/-- The mass is jointly measurable in the rate and the count: it is the
measurable Church mass at the rate. -/
@[trust_claim] theorem density_measurable :
    ENNRealMeasurable (Space.product (FirstOrder.real .positive).space (Space.discrete Nat))
      (fun pair => density pair.1 pair.2) := by
  refine (congrArg (ENNRealMeasurable _) (funext fun pair => ?_)).mp (ennreal_of_nnreal_measurable
    (fun {region} measurable =>
      (MeasurableMap.comp (mass rateValue).evidence.measurable
          (Space.pair_measurable
            (Space.second_measurable (FirstOrder.real .positive).space (Space.discrete Nat))
            (Space.pair_measurable
              (Space.first_measurable (FirstOrder.real .positive).space (Space.discrete Nat))
              (MeasurableMap.constant _ (Space.discrete Unit) ()))))
        (by
          change (realSpace .nonneg).Measurable region

          exact measurable)))
  have law := mass_eval rateValue pair.2 (pair.1, ())
  simp only [ChurchValue.eval, rateValue, phrase_eval, Var.get] at law
  exact congrArg ENNReal.finite law

/-- Semantic Poisson probability kernel from positive rates (`ℝ>0`) to discrete
natural counts, defined by weighting the counting reference measure on `ℕ` by
the Poisson mass density.

**Obligations.** Semantic specification object (`noncomputable`), which coincides
with the `Probability` Poisson law at every positive rate.

**Surface spelling.** Referenced in semantic proofs and conjugate derivations
as `RePPL.Inference.Density.Distributions.Poisson.kernel`. -/
@[api distributions, trust_claim] noncomputable def kernel :
    Kernel (FirstOrder.real .positive).space (Space.discrete Nat) :=
  Kernel.withDensity
    (Kernel.const (FirstOrder.real .positive).space
      (Carrier.Stock.Discrete.discrete Enumeration.nat).measure)
    (Kernel.IsSFinite.const _ (Carrier.Stock.Discrete.discrete Enumeration.nat).finite) density
    density_measurable

/-- At every rate the kernel is Probability's Poisson law. -/
@[trust_claim] theorem kernel_apply (rate : base.Refined .positive) :
    kernel rate = Probability.Analysis.Count.Poisson.law rate.val := by
  show (Carrier.Stock.Discrete.discrete Enumeration.nat).measure.withDensity (density rate) = _
  rw [RePPL.Distributions.Count.counting_stock]
  rfl

/-- At every rate the kernel is a probability law. -/
@[trust_claim] theorem kernel_isProbability (rate : base.Refined .positive) :
    Measure.IsProbability (kernel rate) := by
  rw [kernel_apply]
  exact Probability.Analysis.Count.Poisson.law_isProbability rate.property.1

/-- The Poisson mass is the kernel's density against the stock counting
reference, by the kernel's construction. -/
@[trust_claim] noncomputable def massCertificate :
    Kernel.RadonNikodymDerivative kernel
      (Kernel.const (FirstOrder.real .positive).space
        (Carrier.Stock.Discrete.discrete Enumeration.nat).measure) where
  density := density
  density_measurable := density_measurable
  reconstruct _ := rfl

end RePPL.Inference.Density.Distributions.Poisson

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
