import RePPL.Examples.Alarm
import Trust.Claim

/-! The remaining Alarm requests share the same parameterized source laws.
Posterior/prior ratios retain both programs. Their selected version is zero at
prior-null points, including boundary priors; no division by a zero mass is
silently justified by totalized scalar arithmetic.
-/

set_option autoImplicit false

namespace RePPL.Examples.Alarm

open Ch Ag Problib.Probability

def counting : FiniteMeasure Bool := ⟨[(false, 1), (true, 1)]⟩

@[trust_claim] theorem counting_nonzero : ∀ point : Bool, counting.mass point ≠ 0 := by decide +kernel

def priorMeasure (parameters : Parameters) : FiniteMeasure Bool :=
  Finite.thresholdMeasure parameters.prior

@[trust_claim] theorem prior_out (parameters : Parameters) :
    Finite.RationalOut (prior parameters) () (priorMeasure parameters) :=
  Finite.RationalOut.uniform_threshold (context := []) parameters.prior ()

@[trust_claim] theorem model_density_likelihood (parameters : Parameters) :
    FiniteMeasure.IsDensity (measure parameters) (priorMeasure parameters)
      (fun fault => if fault then parameters.hit else parameters.falseAlarm) := by
  intro fault
  cases fault with
  | false =>
      change parameters.falseWeight + (0 + 0) =
        (Finite.IntervalLiteral.complement parameters.prior + (0 + 0)) * parameters.falseAlarm
      simp only [NNRat.add_zero]
      rfl
  | true =>
      change 0 + (parameters.trueWeight + 0) =
        (0 + (parameters.prior.value + 0)) * parameters.hit
      simp only [NNRat.add_zero, NNRat.zero_add]
      rfl

@[trust_claim] theorem posterior_absolutelyContinuous (parameters : Parameters) (valid : Valid parameters) :
    FiniteMeasure.AbsolutelyContinuous (normalized parameters valid).measure (priorMeasure parameters) := by
  intro point zero
  have rawZero := (model_density_likelihood parameters).absolutelyContinuous point zero
  change (FiniteMeasure.scale (NNRat.inverse (measure parameters).total _)
    (measure parameters)).mass point = 0
  rw [FiniteMeasure.mass_scale, rawZero, NNRat.mul_zero]

def density (parameters : Parameters) (valid : Valid parameters) :
    DensityAnswer (posterior parameters) (Finite.Table.ofFinite counting) :=
  (FiniteRepresentation.ofOut (posterior_out parameters valid)).boolDensity counting
    (by intro point zero; exact False.elim (counting_nonzero point zero))
    (posterior_interpreted parameters valid)

def ratio (parameters : Parameters) (valid : Valid parameters) :
    FiniteDensityRatio (posterior parameters) (prior parameters) :=
  ⟨Finite.Table.ofFinite (priorMeasure parameters),
    (FiniteRepresentation.ofOut (prior_out parameters)).sound,
    (FiniteRepresentation.ofOut (posterior_out parameters valid)).boolDensity
      (priorMeasure parameters) (posterior_absolutelyContinuous parameters valid)
      (posterior_interpreted parameters valid)⟩

/-- The chosen ratio version is zero where the prior assigns no mass. -/
@[trust_claim] theorem ratio_null (parameters : Parameters) (valid : Valid parameters) (point : Bool)
    (zero : (priorMeasure parameters).mass point = 0) :
    (ratio parameters valid).answer.witness point = Problib.Real.NNReal.zero := by
  refine ((ratio parameters valid).answer.realization point).symm.trans ?_
  cases point <;>
    · change (Finite.NNTerm.ofNNRat (FiniteMeasure.densityOf _ _ _)).denote = _
      simp only [FiniteMeasure.densityOf, zero, ↓reduceDIte]
      exact Finite.NNTerm.denote_zero

end RePPL.Examples.Alarm
