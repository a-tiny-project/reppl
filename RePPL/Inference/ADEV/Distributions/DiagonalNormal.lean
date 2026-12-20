module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.DiagonalNormal.Law
public import RePPL.Inference.ADEV.Distributions.Normal
import RePPL.Inference.Density.Registry
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface.Notation
meta import Trust.Claim
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Inference.Density.Registry

@[expose] public section

/-! # The diagonal Normal's reparameterization summary

The summary gives the continuous ADEV fold a whole `Built` at a call of
`diagonalNormal`, so the fold never descends into the sampler's `vmap`. At every
parameter the sampler's law is the standard vector pushed through
`w_d = μ_d + exp ρ_d · ε_d` (`diagonalNormal_affine`), and that map is what the
summary differentiates.

The generated program calls the same sampler at the primal parameters. It
returns each lane's draw with the tangent `μ'_d + (w_d - μ_d) · ρ'_d`, which is
the tangent of `μ_d + exp ρ_d · ε_d` written in the draw rather than in `ε`, and
it carries the unit weight. The tangent is linear in the parameter's tangent and
divides by nothing.

The summary's premise (`Interchange`) is the argument's admissibility and the
interchange of the derivative with the standard vector's integral of the
reparameterized loss. It is proved or left open, never discharged numerically.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.DiagonalNormal

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Scalar Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open RePPL.Distributions RePPL.Distributions.DiagonalNormal
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Dual RePPL.Inference.ADEV.Plan RePPL.Inference.ADEV.Rules
open Probability.Analysis.Real

variable {D : Nat}

/-! ### The reparameterized generated program -/

section Generated

variable {context : Ctx}

/-- The parameter jets: each lane's mean jet and log-scale jet. -/
abbrev ParameterJets (D : Nat) : Ty := dualTy (Code.parameterType D)

/-- The primal parameters, read from the parameter jets bound at the head. The
jets' type is `ParameterJets D` written out. -/
ch def primalParameters over context {D : Nat} (jets : (ℝ × ℝ)^[D] × (ℝ × ℝ)^[D]) ⊢
    ℝ^[D] × ℝ^[D] :=
  (tabulate fun (d : Fin [D]) => jets.1[d].1, tabulate fun (d : Fin [D]) => jets.2[d].1)

/-- The sampler's parameter, replaced by the primal parameters. -/
def primalSubstitution :
    RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] (ParameterJets D :: context) :=
  fun boundVar =>
    match boundVar with
    | .head => primalParameters
    | .tail boundVar => nomatch boundVar

/-- The generated return: each lane's draw `w_d` with its reparameterized
tangent `μ'_d + (w_d - μ_d) · ρ'_d`, at the unit weight. -/
ch def drawReturn over context {D : Nat} (jets : (ℝ × ℝ)^[D] × (ℝ × ℝ)^[D]) (w : ℝ^[D]) ⊢
    (ℝ × ℝ)^[D] × Jet :=
  (tabulate fun (d : Fin [D]) => (w[d], jets.1[d].2 + (w[d] - jets.1[d].1) * jets.2[d].2),
    (1, 0))

/-- The primal parameter of the parameter jets. -/
abbrev primalOf (jets : (ParameterJets D).denote base) : Law.Parameter D :=
  (fun index => (jets.1 index).1, fun index => (jets.2 index).1)

/-- A lane's reparameterized tangent at the parameter jets and a draw. -/
noncomputable def drawTangent (jets : (ParameterJets D).denote base) (point : Law.Draw D)
    (index : Shape.Index [D]) : selection.Carrier :=
  add (jets.1 index).2.val (mul (sub (point index).val (jets.1 index).1.val) (jets.2 index).2.val)

/-- The reparameterized jets of a draw at the parameter jets. -/
noncomputable def drawJets (jets : (ParameterJets D).denote base) (point : Law.Draw D) :
    (dualTy (ty% ℝ^[D])).denote base :=
  fun index => (point index, Carrier.Stock.Real.realLift (drawTangent jets point index))

/-- The generated return reads the draw's reparameterized jets at the unit
weight. -/
theorem drawReturn_eval (pure : Pure (drawReturn (D := D) (context := context)))
    (point : Law.Draw D) (jets : (ParameterJets D).denote base) (rest : Env base context) :
    (drawReturn (D := D) (context := context)).eval base pure (point, jets, rest) =
      (drawJets jets point,
        (Carrier.Stock.Real.realLift (selection.ofRat 1),
          Carrier.Stock.Real.realLift (selection.ofRat 0))) := by
  simp only [drawReturn, phrase_eval, Var.get] <;> rfl

variable (environment : FirstOrderContext context)

/-- The environment beneath the bound parameter jets. -/
abbrev jetEnvironment : FirstOrderContext (ParameterJets D :: dualCtx context) :=
  FirstOrderContext.cons (dual_firstOrder (Code.parameterOrder D))
    (dual_firstOrderContext environment)

noncomputable def primalEvidence :
    ValueEvidence (jetEnvironment (D := D) environment) (Code.parameterOrder D) primalParameters :=
  (ValueEvidence.build? _ _ primalParameters).reconstruct ⟨rfl⟩

theorem primalSubstitution_measurable :
    MeasurableSubstitution (Code.parameterEnvironment D) (jetEnvironment environment)
      primalSubstitution where
  pure := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => (primalEvidence environment).pure
    | _, .tail boundVar => nomatch boundVar
  measurable := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => (primalEvidence environment).measurable
    | _, .tail boundVar => nomatch boundVar

/-- The primal substitution reads the primal pair of the parameter jets. -/
theorem primalSubstitution_eval {pure} (jets : (ParameterJets D).denote base)
    (rest : Env base context) :
    Substitution.eval base (primalSubstitution (D := D) (context := context)) pure (jets, rest) =
      (primalOf jets, ()) := by
  simp only [Substitution.eval, Env.tabulate]
  change (Phrase.eval base (primalParameters (D := D) (context := context)) _ (jets, rest), ()) = _
  simp only [primalParameters, phrase_eval, Var.get] <;> rfl

noncomputable def drawEvidence :
    ValueEvidence (FirstOrderContext.cons (.tensor [D] (.real .all)) (jetEnvironment environment))
      (.product (dual_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))) jetFirstOrder)
      drawReturn :=
  (ValueEvidence.build? _ _ drawReturn).reconstruct ⟨rfl⟩

/-- The draw and its returned jets carry their own continuation reading. -/
theorem drawnReading :
    FirstOrderInterpretation (jetEnvironment environment)
      (.product (dual_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))) jetFirstOrder)
      (.bind ((Code.diagonalNormal (D := D)).subst primalSubstitution) (.ret drawReturn)) :=
  FirstOrderInterpretation.bind
    ((Code.diagonalNormalReading D).subst (jetEnvironment environment) primalSubstitution
      (fun boundVar =>
        Meaning.Safe.of_pure ((primalSubstitution_measurable environment).pure boundVar) _))
    (FirstOrderInterpretation.ret (value := _) (drawEvidence environment).pure)

/-- The generated program at a call of the sampler: bind the parameter jets,
draw from the same sampler at the primal parameters, and return the draw's
reparameterized jets at the unit weight. -/
@[trust_claim] noncomputable def generated
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] context)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (substitution .head))) :
    Generated environment (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])) where
  program :=
    ch% do
      let jets ← pure (dualValue (substitution .head))
      let draw ← (Code.diagonalNormal (D := D)).subst primalSubstitution
      return drawReturn
  interpretation := FirstOrderInterpretation.bind
    (FirstOrderInterpretation.ret (o := dual_firstOrder (Code.parameterOrder D)) (value := _)
      dualEvidence.pure)
    (drawnReading environment)

end Generated

/-- The draw's reparameterized jets are measurable in the noise. -/
theorem drawJets_measurable (jets : (ParameterJets D).denote base) :
    MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all)
      (dual_firstOrder (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))).space
      (fun noise => drawJets jets (Law.affineVector (primalOf jets) noise)) :=
  Space.pi_map
    (functions := fun index draw =>
      (Law.lineAffine (jets.1 index).1.val (jets.2 index).1.val draw,
        Carrier.Stock.Real.realLift (add (jets.1 index).2.val
          (mul
            (sub (Law.laneAffine (jets.1 index).1.val (jets.2 index).1.val draw.val)
              (jets.1 index).1.val)
            (jets.2 index).2.val))))
    fun _ =>
      Space.pair_measurable (Law.lineAffine_measurable _ _)
        (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
          (measurable_add (MeasurableMap.constant _ _ _)
            (measurable_mul
              (measurable_sub
                (MeasurableMap.comp (Law.laneAffine_measurable _ _)
                  (real_inclusion_measurable .all))
                (MeasurableMap.constant _ _ _))
              (MeasurableMap.constant _ _ _))))

/-- The generated program's law at a dual environment: the standard vector
pushed through the draw's reparameterized jets at the primal parameters, at the
unit weight. -/
@[trust_claim] theorem generated_kernel {context : Ctx} (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] context)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (substitution .head)))
    (dualInput : Env base (dualCtx context)) :
    (generated environment substitution dualEvidence).interpretation.kernel dualInput =
      (Law.standardVector D).map
        (fun noise =>
          (drawJets ((dualValue (substitution .head)).eval base dualEvidence.pure dualInput)
              (Law.affineVector
                (primalOf ((dualValue (substitution .head)).eval base dualEvidence.pure dualInput))
                noise),
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0))))
        (Space.pair_measurable (drawJets_measurable _)
          (MeasurableMap.constant _ _
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0)))) := by
  let jets := (dualValue (substitution .head)).eval base dualEvidence.pure dualInput
  simp only [generated]
  erw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder (Code.parameterOrder D))
      dualEvidence.pure (k := drawnReading environment),
    bind_return_apply (.tensor [D] (.real .all)) drawReturn (drawEvidence environment).pure,
    FirstOrderInterpretation.kernel_subst_apply _ (Code.diagonalNormalReading D)
      (primalSubstitution_measurable environment).pure
      (fun boundVar => Meaning.Safe.of_pure
        ((primalSubstitution_measurable environment).pure boundVar) _)]
  erw [primalSubstitution_eval]
  change ((Code.diagonalNormalReading D).kernel (primalOf jets, ())).map _ _ = _
  rw [Law.diagonalNormal_affine]
  erw [Measure.map_comp]
  simp only [drawReturn, phrase_eval, Var.get] <;> rfl

/-! ### The summary -/

/-- The summary's premise at an argument and a loss. Along every related curve
that stays in the loss's domain near zero, the argument is admissible at the
curve's origin, and the derivative of the reparameterized expectation passes
under the standard vector's integral. The pointwise derivative it names is the
loss's tangent at the draw's reparameterized jets. -/
abbrev Interchange {context : Ctx} (argument : context ⊢ Code.parameterType D)
    (pure : Pure argument) (dualPure : Pure (dualValue argument))
    (loss : Loss context (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))) : Prop :=
  AlongRelated context loss.domain fun curve dualInput =>
    Admissible .two argument pure (curve zero) ∧
      ∃ (family : IntegralFamily (Law.standardVector D)) (slope : selection.Carrier),
        (∀ step noise,
            family.integrand step noise =
              loss.value (curve step)
                (Law.affineVector (argument.eval base pure (curve step)) noise)) ∧
          DifferentiatesUnderIntegral family zero (fun noise =>
              let jets := (dualValue argument).eval base dualPure dualInput
              (loss.dual dualInput (drawJets jets (Law.affineVector (primalOf jets) noise))).2)
            slope

/-- The reparameterization summary. A call of the sampler at a measurable
parameter is sound against a loss when the summary's premise holds. -/
@[trust_claim] theorem diagonalNormal_sound {context : Ctx}
    (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [Code.parameterType D] context)
    (measurable : MeasurableSubstitution (Code.parameterEnvironment D) environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue (substitution .head)))
    (loss : Loss context (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])))
    (interchange : Interchange (substitution .head) (measurable.pure .head) dualEvidence.pure
      loss) :
    Sound
      ((Code.diagonalNormalReading D).subst environment substitution
        (fun boundVar => Meaning.Safe.of_pure (measurable.pure boundVar) _))
      (generated environment substitution dualEvidence) loss := by
  intro curve dualInput related inside
  obtain ⟨admissible, family, slope, integrand, differentiates⟩ :=
    interchange curve dualInput related inside
  let jets := (dualValue (substitution .head)).eval base dualEvidence.pure dualInput
  have parametersRelated :=
    dualValue_related (substitution .head) (measurable.pure .head) related admissible
  have atZero : (substitution .head).eval base (measurable.pure .head) (curve zero) =
      primalOf jets :=
    Prod.ext (funext fun index => Subtype.ext (parametersRelated.1 index).1)
      (funext fun index => Subtype.ext (parametersRelated.2 index).1)
  have pointwise : ∀ noise,
      family.integrand zero noise =
        (loss.dual dualInput (drawJets jets (Law.affineVector (primalOf jets) noise))).1 := by
    intro noise
    rw [integrand, atZero]
    let point := Law.affineVector (primalOf jets) noise
    let direction : Law.Draw D := fun index =>
      Carrier.Stock.Real.realLift (drawTangent jets point index)
    have lineRelated := loss.related curve dualInput related inside _ _
      (line_related (side := .two) (Euclidean.tensor [D] .real) point direction)
    have lineAt := (Euclidean.tensor [D] .real).line_zero point direction
    exact (congrArg (loss.value (curve zero)) lineAt).symm.trans lineRelated.1
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, differentiates.2.2, ?_⟩
  · change HasRealIntegral
      (((Code.diagonalNormalReading D).subst environment substitution
      (fun boundVar => Meaning.Safe.of_pure (measurable.pure boundVar) _)).kernel
        (curve step))
      (loss.value (curve step)) (family.value step)
    erw [FirstOrderInterpretation.kernel_subst_apply _ (Code.diagonalNormalReading D) measurable.pure
      (fun boundVar => Meaning.Safe.of_pure (measurable.pure boundVar) _)]
    change HasRealIntegral ((Code.diagonalNormalReading D).kernel
      ((substitution .head).eval base (measurable.pure .head) (curve step), ())) _ _
    rw [Law.diagonalNormal_affine]
    exact Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
      (loss.value_measurable (curve step)) ((family.certified step).congr (integrand step))
  · simp only [generated]
    erw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder (Code.parameterOrder D))
        dualEvidence.pure (k := drawnReading environment),
      bind_return_apply (.tensor [D] (.real .all)) drawReturn (drawEvidence environment).pure,
      FirstOrderInterpretation.kernel_subst_apply _ (Code.diagonalNormalReading D)
        (primalSubstitution_measurable environment).pure
      (fun boundVar => Meaning.Safe.of_pure
        ((primalSubstitution_measurable environment).pure boundVar) _)]
    erw [primalSubstitution_eval]
    change Probability.Inference.Derivative.Continuous.Estimates
      (((Code.diagonalNormalReading D).kernel (primalOf jets, ())).map _ _) _ _ _ _
    rw [Law.diagonalNormal_affine]
    erw [Measure.map_comp]
    rw [Probability.Inference.Derivative.Continuous.Estimates.map_iff _ _ _
        (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
    refine ⟨(family.certified zero).congr fun noise => ?_, differentiates.2.1.congr fun noise => ?_⟩
    · rw [drawReturn_eval]
      simp only [LossData.primalReadout]
      simp only [Carrier.Stock.Real.realLift, ofRat_one, mul_one]
      exact pointwise noise
    · rw [drawReturn_eval]
      simp only [LossData.tangentReadout]
      simp only [Carrier.Stock.Real.realLift, ofRat_one, ofRat_zero, mul_one, mul_zero, add_zero]
      rfl

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- A call's substitution is measurable when its argument is. -/
@[trust_claim] theorem callSubstitution_measurable (environment : FirstOrderContext context)
    (argument : context ⊢ Code.parameterType D)
    (evidence : ValueEvidence environment (Code.parameterOrder D) argument) :
    MeasurableSubstitution (Code.parameterEnvironment D) environment
      (Law.callSubstitution argument) where
  pure := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => evidence.pure
    | _, .tail boundVar => nomatch boundVar
  measurable := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => evidence.measurable
    | _, .tail boundVar => nomatch boundVar

/-- The summary at a call site: a whole `Built` for `diagonalNormal argument`,
from the argument's evidence, its dual's evidence, and the summary's premise,
which need hold only along related curves that stay in the loss's domain near
zero. -/
@[church, trust_claim]
noncomputable def diagonalNormalCall (environment : FirstOrderContext context)
    (argument : context ⊢ Code.parameterType D)
    (evidence : ValueEvidence environment (Code.parameterOrder D) argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (Code.parameterOrder D)) (dualValue argument))
    (loss : Loss context (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])))
    (interchange : Interchange argument evidence.pure dualEvidence.pure loss) :
    Built environment (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D]))
      ((Code.diagonalNormal (D := D)).subst (Law.callSubstitution argument)) loss where
  interpretation := (Code.diagonalNormalReading D).subst environment (Law.callSubstitution argument)
    (fun boundVar =>
      Meaning.Safe.of_pure
        ((callSubstitution_measurable environment argument evidence).pure boundVar) _)
  generated := generated environment (Law.callSubstitution argument) dualEvidence
  sound := diagonalNormal_sound environment (Law.callSubstitution argument)
    (callSubstitution_measurable environment argument evidence) dualEvidence loss interchange

end Call

end RePPL.Inference.ADEV.Distributions.DiagonalNormal
