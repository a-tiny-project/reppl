module

public import Examples.OrnsteinUhlenbeck.Model
public import Probability.Analysis.OrnsteinUhlenbeck.Observables
public import RePPL.Ch.Meaning.Fold.Kernel
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.OrnsteinUhlenbeck

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open Ch.Carrier.Base Ch.Carrier.Space Ch.Carrier.Stock.Real Ch.Surface.Derived.ListLaw
open Ch.Meaning Ch.Meaning.Safe.FirstOrder Ch.Meaning.FirstOrder.Values
open Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open RePPL.Distributions.Normal.Polar.Family.Kernel
open Probability Probability.Measure Probability.Measure.Real
open Probability.Real Probability.Real.Construction.Dedekind
open Probability.Analysis.OrnsteinUhlenbeck

abbrev Γ : Ctx := [.list .unit, .real .positive]

theorem inputs : FirstOrderContext Γ := ⟨.list .unit, .real .positive, trivial⟩

theorem loopInputs : FirstOrderContext (.unit :: .real .all :: Γ) := ⟨.unit, .real .all, inputs⟩

theorem read_lift (μ : Measure borel) :
    (μ.map realLift realLift_measurable).map realEquivalence.forward realEquivalence.forward_measurable =
      μ := by
  rw [Measure.map_comp]
  exact Measure.map_id μ

@[trust_claim] theorem evolve_kernel (i : FirstOrderInterpretation inputs (.real .all) evolve)
    (ρ : Env base Γ) :
    (i.kernel ρ).map realEquivalence.forward realEquivalence.forward_measurable =
      terminal (euler ρ.2.1.val) (denoteDecode base .unit ρ.1).length := by
  unfold evolve at i ⊢
  rw [i.kernel_foldM (ec := loopInputs) ⟨by safe⟩ ⟨by safe⟩ rfl (Safe.var .head)]
  rw [Kernel.foldList_map_of_lumpsOn (outputStep := euler ρ.2.1.val)
    realEquivalence.forward_measurable borel.univ _ (fun _ _ => Measure.ae_of_forall (fun _ => trivial))
    _ _ (Measure.ae_of_forall (fun _ => trivial))]
  · erw [gaussian_call_kernel rfl (Safe.of_pure rfl _), read_lift]
    simp only [phrase_eval, Var.get, Distributions.Normal.kernel_apply]
    change (Analysis.Gaussian.law (selection.ofRat 0) (selection.ofRat 1)).bind _ = _
    rw [ofRat_zero, ofRat_one]
    rfl
  · intro y x _
    unfold FirstOrderInterpretation.stepKernelAt
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind_ret (.real .all) rfl _
      (FirstOrderInterpretation.ret rfl) _ (by
        simp only [phrase_eval, Var.get]
        exact MeasurableMap.identity _)]
    simp only [phrase_eval, Var.get]
    erw [Measure.map_id, gaussian_call_kernel rfl (Safe.of_pure rfl _), read_lift]
    rw [euler, Analysis.Gaussian.affineKernel_apply, zero_add, ← ofRat_one]
    simp only [phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, Distributions.Normal.kernel_apply]
    rfl

open Ch.Syntax.Binding

theorem evolve_call :
    evolve.call (.cons (.var .head) (.cons (.var (.tail .head)) .nil)) = evolve := by
  let args : Assignment Γ Γ := .cons (.var .head) (.cons (.var (.tail .head)) .nil)
  have same : (@args.substitution : Substitution Γ Γ) = @Substitution.id Γ := by
    funext ty v
    cases v with
    | head => rfl
    | tail v =>
      cases v with
      | head => rfl
      | tail v => nomatch v
  rw [Phrase.call_eq_subst]
  exact (congrArg (fun σ : Substitution Γ Γ => evolve.subst σ) same).trans evolve.subst_id

@[trust_claim] theorem scored_kernel (i : FirstOrderInterpretation inputs (.real .all) scored)
    (ρ : Env base Γ) :
    (i.kernel ρ).map realEquivalence.forward realEquivalence.forward_measurable =
      (terminal (euler ρ.2.1.val) (denoteDecode base .unit ρ.1).length).withDensity quadratic := by
  revert i
  rw [scored, evolve_call]
  intro i
  have source := evolve_kernel (i.source (a := .real .all)) ρ
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro f mf
  have read := mf.comp realEquivalence.forward_measurable
  rw [lintegral_map _ _ _ mf, FirstOrderInterpretation.kernel_bind_apply (.real .all) i
    ⟨by safe⟩, Measure.lintegral_bind _ _ read, lintegral_withDensity _ quadratic_measurable mf,
    ← source, lintegral_map _ _ _ (quadratic_measurable.mul mf)]
  apply lintegral_congr
  intro x
  rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind_apply .unit _
    (FirstOrderInterpretation.ret rfl), FirstOrderInterpretation.kernel_score_apply _ rfl,
    Measure.smul_bind, Measure.dirac_bind, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval rfl, lintegral_smul_measure, lintegral_dirac _ _ read]
  simp only [phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval]
  rfl

open Inference.Core.Law

abbrev Family := LawFamily (environment Γ) (space (.real .all))

noncomputable def encode := Inference.Exact.Encoded.lawEncoding
  (Inference.Exact.Encoded.Encoding.closed inputs).measurable

noncomputable def value (x : (space (.real .all)).Carrier) : selection.Carrier :=
  realEquivalence.forward (Ch.Meaning.Space.Comparison.toAtomic (.real .all) x)

theorem value_measurable : MeasurableMap (space (.real .all)).toMeasurable borel value :=
  MeasurableMap.comp realEquivalence.forward_measurable (toAtomic_measurable (.real .all))

noncomputable def read (ν : Family) (ρ : Env base Γ) : Measure borel :=
  (firstOrderKernel inputs (.real .all) ν ρ).map realEquivalence.forward
    realEquivalence.forward_measurable

theorem read_integral (ν : Family) (ρ : Env base Γ) {f : selection.Carrier → ENNReal}
    (mf : ENNRealMeasurable borel f) :
    lintegral (read ν ρ) f = lintegral (ν (encode ρ)).val (fun x => f (value x)) := by
  erw [read, firstOrderKernel_apply, lawMeasure_eq, lintegral_map _ _ _ mf,
    lintegral_map _ _ _ (mf.comp realEquivalence.forward_measurable)]
  · rfl
  · exact realEquivalence.forward_measurable

noncomputable abbrev program := churchLawSubject Γ .sfin (.real .all)

@[trust_claim] theorem scored_law {ν : Family} (sem : Inference.Core.Answer.Sem program scored ν)
    (ρ : Env base Γ) :
    read ν ρ =
      (terminal (euler ρ.2.1.val) (denoteDecode base .unit ρ.1).length).withDensity quadratic := by
  obtain ⟨safety, rfl⟩ := sem
  have same := scored_kernel ⟨safety⟩ ρ
  rw [FirstOrderInterpretation.kernel_apply] at same
  rw [read, firstOrderKernel_apply, QuasiBorel.Hom.comp_apply, lawMeasure_embed]
  exact same

end Examples.OrnsteinUhlenbeck
