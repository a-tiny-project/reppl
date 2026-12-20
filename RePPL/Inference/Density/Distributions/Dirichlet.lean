module

public import RePPL.Distributions.Dirichlet.Law
public import RePPL.Inference.Density.Distributions.Gamma
public import RePPL.Inference.Density.Request
import RePPL.Inference.Density.Registry
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # The Dirichlet density

The Dirichlet law lives on the open simplex, which has no volume in the
coordinates it fills, so its density is against Lebesgue measure on the
simplex, carried to the positive tensors by reading each coordinate as a
positive real (`reference`). λCh has no stock reference for a simplex, so the
certificate names this one. Against it the law has Probability's Dirichlet density
at the tensor's lanes (`law_map_withDensity`).

A program that calls the sampler needs no registered interpretation: the code
is a `vmap` of Gamma calls and a return, which `derive` builds from the Gamma
registrations. At a call `code dimension concentration` the density registers
as a certificate (`dirichletCallCertificate`), and `dirichlet_call_law` states
the call kernel at every first-order reading.

The certificate names its density `dirichletCallDensity`, which
`Dirichlet.Realizer` computes as Church code through the `lgamma` row.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.Dirichlet

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Density.Registry RePPL.Inference.Density.Kind RePPL.Inference.Density.Likelihood RePPL.Inference.Density.Range RePPL.Inference.Density.Range.Interval RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Attempt RePPL.Inference.Exact.Church RePPL.Inference.Density.Request RePPL.Inference.Exact.Deterministic RePPL.Inference.Exact.Forms.MonteCarlo RePPL.Inference.Exact.Mass RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

variable {dimension : Nat}

@[church] theorem total_var_admitted {Γ : Ctx} {k : Nat}
    (i : Var Γ (RePPL.Distributions.Dirichlet.Code.Weights dimension)) (h : k ≤ dimension) :
    (RePPL.Distributions.Dirichlet.Code.total (.var i) k h).admitted = true :=
  RePPL.Distributions.Dirichlet.Law.total_pure rfl k h

/-- Lebesgue measure on the open simplex, on the positive tensors. -/
@[trust_claim] noncomputable def reference (dimension : Nat) :
    Measure (FirstOrder.tensor [dimension + 1] (.real .positive)).space :=
  (simplex dimension).map RePPL.Distributions.Dirichlet.Code.tensorOf RePPL.Distributions.Dirichlet.Code.tensorOf_measurable

/-- The Dirichlet density at a concentration, read at a tensor's lanes. -/
noncomputable def tensorDensity
    (concentration point : Shape.Index [dimension + 1] → base.Refined .positive) : ENNReal :=
  Analysis.Dirichlet.density (RePPL.Distributions.Dirichlet.Code.lanes concentration) (RePPL.Distributions.Dirichlet.Code.lanes point)

/-- The Dirichlet density is jointly measurable in the concentration and the
point. -/
theorem density_jointly_measurable :
    ENNRealMeasurable
      (Space.product (Space.pi (fun _ : Fin (dimension + 1) => borel))
        (Space.pi (fun _ : Fin (dimension + 1) => borel)))
      (fun pair => Analysis.Dirichlet.density pair.1 pair.2) :=
  ((ofReal_measurable.comp (MeasurableMap.comp inverse_measurable
        (MeasurableMap.comp toReal_measurable
          (Analysis.Dirichlet.family dimension).normalizer_measurable.measurableMap))).comp
      (Space.first_measurable _ _)).mul
    (Analysis.Dirichlet.weight_jointly_measurable (dimension + 1))

/-- On the positive tensors the Dirichlet law has Probability's Dirichlet density at
the lanes, against Lebesgue measure on the simplex. -/
@[trust_claim] theorem law_map_withDensity
    (concentration : Shape.Index [dimension + 1] → base.Refined .positive) :
    (Analysis.Dirichlet.law (RePPL.Distributions.Dirichlet.Code.lanes concentration)).map RePPL.Distributions.Dirichlet.Code.tensorOf RePPL.Distributions.Dirichlet.Code.tensorOf_measurable =
      (reference dimension).withDensity (tensorDensity concentration) := by
  have positive : ∀ lane, lt zero (RePPL.Distributions.Dirichlet.Code.lanes concentration lane) := fun lane =>
    (concentration (lane, ())).property
  have densityMeasurable : ENNRealMeasurable
      (FirstOrder.tensor [dimension + 1] (.real .positive)).space (tensorDensity concentration) :=
    (Analysis.Dirichlet.density_measurable (RePPL.Distributions.Dirichlet.Code.lanes concentration)).comp RePPL.Distributions.Dirichlet.Code.lanes_measurable
  have readBack : (simplex dimension).AEEq (Analysis.Dirichlet.density (RePPL.Distributions.Dirichlet.Code.lanes concentration))
      (fun point => tensorDensity concentration (RePPL.Distributions.Dirichlet.Code.tensorOf point)) :=
    (simplex_ae_positive dimension).mono fun point inside => by
      show _ = Analysis.Dirichlet.density (RePPL.Distributions.Dirichlet.Code.lanes concentration)
          (RePPL.Distributions.Dirichlet.Code.lanes (RePPL.Distributions.Dirichlet.Code.tensorOf point))
      rw [RePPL.Distributions.Dirichlet.Law.lanes_tensorOf inside]
  rw [Analysis.Dirichlet.law_eq_withDensity positive, Measure.withDensity_congr_ae readBack]
  exact Measure.map_withDensity _ _ RePPL.Distributions.Dirichlet.Code.tensorOf_measurable densityMeasurable

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- Reading a call's concentration is measurable. -/
theorem callConcentration_measurable {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] (.real .positive))
      concentration) :
    MeasurableMap environment.space (RePPL.Distributions.Dirichlet.Code.weightsEnvironment dimension).space
      (fun input => (concentration.eval base evidence.pure input, ())) :=
  Space.pair_measurable evidence.measurable (MeasurableMap.constant _ _ ())

/-- The kernel of a call at every first-order reading, precomposed with
its arguments. -/
@[church, trust_claim] theorem dirichlet_call_law {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] (.real .positive)) concentration)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.tensor [dimension + 1] (.real .positive) : FirstOrder (RePPL.Distributions.Dirichlet.Code.Weights dimension))
      (RePPL.Distributions.Dirichlet.Code.code dimension concentration)) :
    interpretation.kernel =
      (RePPL.Distributions.Dirichlet.Code.kernel dimension).precomp _ (callConcentration_measurable evidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.kernel input = _
  rw [RePPL.Distributions.Dirichlet.Law.code_kernel evidence.pure]
  rfl

/-- A call's density is jointly measurable, through its concentration's
evidence. -/
theorem callDensity_measurable {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] (.real .positive)) concentration)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable
      (Space.product source (FirstOrder.tensor [dimension + 1] (.real .positive)).space)
      (fun pair =>
        tensorDensity (concentration.eval base evidence.pure (encode pair.1)) pair.2) := by
  have lanesRead : MeasurableMap
      (Space.product source (FirstOrder.tensor [dimension + 1] (.real .positive)).space)
      (Space.product (Space.pi (fun _ : Fin (dimension + 1) => borel))
        (Space.pi (fun _ : Fin (dimension + 1) => borel)))
      (fun pair =>
        (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base evidence.pure (encode pair.1)), RePPL.Distributions.Dirichlet.Code.lanes pair.2)) :=
    Space.pair_measurable
      (MeasurableMap.comp RePPL.Distributions.Dirichlet.Code.lanes_measurable
        (MeasurableMap.comp evidence.measurable
          (MeasurableMap.comp measurable (Space.first_measurable _ _))))
      (MeasurableMap.comp RePPL.Distributions.Dirichlet.Code.lanes_measurable (Space.second_measurable _ _))
  have composed := density_jointly_measurable.comp lanesRead
  unfold tensorDensity
  exact composed

/-- The Dirichlet density at a call's concentration, at every encoded point. -/
noncomputable def dirichletCallDensity {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] (.real .positive)) concentration)
    (encode : α → Env base context) :
    α → (Shape.Index [dimension + 1] → base.Refined .positive) → ENNReal :=
  fun parameter => tensorDensity (concentration.eval base evidence.pure (encode parameter))

/-- The density of `code dimension concentration` against Lebesgue measure on
the simplex, at every encoded point. It reads the call's kernel through
`code_kernel`. -/
@[church, trust_claim]
noncomputable def dirichletCallCertificate {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] (.real .positive)) concentration)
    (interpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.tensor [dimension + 1] (.real .positive) : FirstOrder (RePPL.Distributions.Dirichlet.Code.Weights dimension))
      (RePPL.Distributions.Dirichlet.Code.code dimension concentration))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (interpretation.kernel.precomp encode measurable)
      (Kernel.const source (reference dimension)) where
  density := dirichletCallDensity evidence encode
  density_measurable := callDensity_measurable evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.kernel (encode parameter)) _ _
    rw [RePPL.Distributions.Dirichlet.Law.code_kernel evidence.pure, RePPL.Distributions.Dirichlet.Code.kernel_apply]
    exact law_map_withDensity _

end Call

end RePPL.Inference.Density.Distributions.Dirichlet
