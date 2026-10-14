import RePPL.Distributions.Dirichlet.Law
import RePPL.Distributions.Gamma.Density
import RePPL.Ag.Continuous.Density
import RePPL.Ag.Continuous.Registry
import Trust.Claim

/-! # The Dirichlet density

The Dirichlet law lives on the open simplex, which has no volume in the
coordinates it fills, so its density is against Lebesgue measure on the
simplex, carried to the positive tensors by reading each coordinate as a
positive real (`reference`). λCh has no stock reference for a simplex, so the
certificate names this one. Against it the law has Problib's Dirichlet density
at the tensor's lanes (`law_map_withDensity`).

A program that calls the sampler needs no registered interpretation: the code
is a `vmap` of Gamma calls and a return, which `derive` builds from the Gamma
registrations. At a call `code dimension concentration` the density registers
as a certificate (`dirichletCallCertificate`), and `dirichlet_call_law` restates
the call kernel as `⟦i⟧ = K` for the registry.

The certificate names its density `dirichletCallDensity`, which
`Dirichlet.Realizer` computes as Church code through the `lgamma` row.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Dirichlet

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

variable {dimension : Nat}

/-- Lebesgue measure on the open simplex, on the positive tensors. -/
@[trust_claim] noncomputable def reference (dimension : Nat) :
    Measure (FirstOrder.tensor [dimension + 1] .positive).space :=
  (simplex dimension).map tensorOf tensorOf_measurable

/-- The Dirichlet density at a concentration, read at a tensor's lanes. -/
noncomputable def tensorDensity (concentration point : Shape.Index [dimension + 1] → base.positive) :
    ENNReal :=
  Analysis.Dirichlet.density (lanes concentration) (lanes point)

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
    (Space.first_measurable _ _)).mul (Analysis.Dirichlet.weight_jointly_measurable (dimension + 1))

/-- On the positive tensors the Dirichlet law has Problib's Dirichlet density at
the lanes, against Lebesgue measure on the simplex. -/
@[trust_claim] theorem law_map_withDensity
    (concentration : Shape.Index [dimension + 1] → base.positive) :
    (Analysis.Dirichlet.law (lanes concentration)).map tensorOf tensorOf_measurable =
      (reference dimension).withDensity (tensorDensity concentration) := by
  have positive : ∀ lane, lt zero (lanes concentration lane) :=
    fun lane => (concentration (lane, ())).property
  have densityMeasurable : ENNRealMeasurable (FirstOrder.tensor [dimension + 1] .positive).space
      (tensorDensity concentration) :=
    (Analysis.Dirichlet.density_measurable (lanes concentration)).comp lanes_measurable
  have readBack : (simplex dimension).AEEq (Analysis.Dirichlet.density (lanes concentration))
      (fun point => tensorDensity concentration (tensorOf point)) :=
    (simplex_ae_positive dimension).mono fun point inside => by
      show _ = Analysis.Dirichlet.density (lanes concentration) (lanes (tensorOf point))
      rw [lanes_tensorOf inside]
  rw [Analysis.Dirichlet.law_eq_withDensity positive, Measure.withDensity_congr_ae readBack]
  exact Measure.map_withDensity _ _ tensorOf_measurable densityMeasurable

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- Reading a call's concentration is measurable. -/
theorem callConcentration_measurable {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] .positive) concentration) :
    MeasurableMap environment.space (weightsEnvironment dimension).space
      (fun input => (concentration.eval base evidence.pure input, ())) :=
  Space.pair_measurable evidence.measurable (MeasurableMap.constant _ _ ())

/-- Registry adapter. `@[church]` reads a law only as `⟦i⟧ = K` today, so this
restates `code_kernel` in that form at every interpretation of a call. It adds
no mathematics. The registry's maintainers own its removal, once the registry
reads the law-native form. -/
@[church, trust_claim] theorem dirichlet_call_law {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] .positive) concentration)
    (interpretation : Interpretation environment
      (.tensor [dimension + 1] .positive : FirstOrder (Weights dimension))
      (code dimension concentration)) :
    ⟦interpretation⟧ = (kernel dimension).precomp _ (callConcentration_measurable evidence) := by
  refine Kernel.ext fun input => ?_
  show interpretation.meaning.kernel input = _
  rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
    code_kernel evidence.pure]
  rfl

/-- A call's density is jointly measurable, through its concentration's
evidence. -/
theorem callDensity_measurable {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] .positive) concentration)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source (FirstOrder.tensor [dimension + 1] .positive).space)
      (fun pair => tensorDensity (concentration.eval base evidence.pure (encode pair.1)) pair.2) := by
  have lanesRead : MeasurableMap
      (Space.product source (FirstOrder.tensor [dimension + 1] .positive).space)
      (Space.product (Space.pi (fun _ : Fin (dimension + 1) => borel))
        (Space.pi (fun _ : Fin (dimension + 1) => borel)))
      (fun pair => (lanes (concentration.eval base evidence.pure (encode pair.1)), lanes pair.2)) :=
    Space.pair_measurable
      (MeasurableMap.comp lanes_measurable (MeasurableMap.comp evidence.measurable
        (MeasurableMap.comp measurable (Space.first_measurable _ _))))
      (MeasurableMap.comp lanes_measurable (Space.second_measurable _ _))
  have composed := density_jointly_measurable.comp lanesRead
  unfold tensorDensity
  exact composed

/-- The Dirichlet density at a call's concentration, at every encoded point. -/
noncomputable def dirichletCallDensity {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] .positive) concentration)
    (encode : α → Env base context) :
    α → (Shape.Index [dimension + 1] → base.positive) → ENNReal :=
  fun parameter => tensorDensity (concentration.eval base evidence.pure (encode parameter))

/-- The density of `code dimension concentration` against Lebesgue measure on
the simplex, at every encoded point. It reads the call's kernel through
`code_kernel`. -/
@[church, trust_claim]
noncomputable def dirichletCallCertificate {concentration : context ⊢ ℝ>0^[dimension + 1]}
    (evidence : ValueEvidence environment (.tensor [dimension + 1] .positive) concentration)
    (interpretation : Interpretation environment
      (.tensor [dimension + 1] .positive : FirstOrder (Weights dimension))
      (code dimension concentration))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (⟦interpretation⟧.precomp encode measurable)
      (Kernel.const source (reference dimension)) where
  density := dirichletCallDensity evidence encode
  density_measurable := callDensity_measurable evidence encode measurable
  reconstruct parameter := by
    show Measure.IsDensity (interpretation.meaning.kernel (encode parameter)) _ _
    rw [← HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation interpretation,
      code_kernel evidence.pure, kernel_apply]
    exact law_map_withDensity _

end Call

end RePPL.Distributions.Dirichlet
