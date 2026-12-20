module

public import Examples.OrnsteinUhlenbeck.Approximation
public import RePPL.Inference.Weighted.Compose
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Carrier.Space
open Ch.Meaning.Safe.FirstOrder Ch.Carrier.Stock.Real
open Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.OrnsteinUhlenbeck
open RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Weighting
open RePPL.Inference.Weighted.Compose Probability.Inference

abbrev lane := Ty.product (.real .all) (.real .nonneg)

theorem laneType : Syntax.FirstOrder lane := .product (.real .all) (.real .nonneg)

theorem interpretation : FirstOrderInterpretation inputs laneType draw := by
  obtain ⟨safe, _⟩ := sampler.realization
  exact ⟨safe⟩

noncomputable def attach (x : selection.Carrier) : lane.denote base :=
  (realLift x, NNReal.ofReal (mul x x))

theorem attach_measurable : MeasurableMap borel laneType.space attach :=
  Space.pair_measurable realLift_measurable (weight_measurable_of_finite quadratic_measurable)

@[trust_claim] theorem draw_kernel (i : FirstOrderInterpretation inputs laneType draw)
    (ρ : Input) : i.kernel ρ =
      (terminal (euler (stepSize ρ)) (steps ρ)).map attach attach_measurable := by
  revert i
  erw [draw, evolve_call]
  intro i
  erw [weightedBind_delivers inputs (.real .all) (.real .all) ⟨by safe⟩ ⟨by safe⟩]
  erw [FirstOrderInterpretation.kernel_bind_ret (.real .all) rfl _
    (FirstOrderInterpretation.ret rfl) _ (by
      simp only [phrase_eval, Var.get]
      exact Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))]
  have src := evolve_kernel ⟨by safe⟩ ρ
  unfold stepSize steps
  erw [← src, Measure.bind_map, Measure.map_comp]
  refine Eq.trans ?_ (Measure.bind_deterministic _ _ _)
  refine congrArg (Measure.bind _) (Kernel.ext fun x => ?_)
  erw [Kernel.precomp_apply, reweight_apply, sectionAt_apply,
    weightedBind_delivers (FirstOrderContext.cons (.real .all) inputs) .unit (.real .all)
      ⟨by safe⟩ ⟨by safe⟩]
  erw [FirstOrderInterpretation.kernel_ret_bind .unit rfl _ (FirstOrderInterpretation.ret rfl),
    FirstOrderInterpretation.kernel_ret_eval rfl, Measure.dirac_bind, reweight_apply, sectionAt_apply,
    FirstOrderInterpretation.kernel_ret_bind (.real .all) rfl _ (FirstOrderInterpretation.ret rfl),
    FirstOrderInterpretation.kernel_ret_eval rfl, Measure.map_dirac,
    Kernel.deterministic_apply]
  simp only [phrase_eval, Phrase.weaken_read, Var.get, UnaryOp.eval, BinaryOp.eval]
  change Measure.dirac _ (x, NNReal.mul (NNReal.ofRat 1 (by decide))
    (NNReal.mul (NNReal.ofReal (mul x.val x.val)) (NNReal.ofRat 1 (by decide)))) = _
  rw [NNReal.ofRat_one, NNReal.one_mul, NNReal.mul_one]
  rfl

end Examples.OrnsteinUhlenbeck
