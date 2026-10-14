import RePPL.Distributions.Normal.Polar.Family
import RePPL.Ag.Continuous.ADEV.Plan
import RePPL.Ag.Continuous.Registry
import RePPL.Ch.Semantics.Substitution
import Trust.Claim

/-! The `gaussian` reparameterization summary of the continuous ADEV fold.

The `gaussian` sampler takes a real mean and a positive variance. It retries a
polar proposal until it accepts, and the accept decision reads only the Uniform
draws. So at every typed argument its law is one parameter-free law pushed
through the affine finish: the standard Normal mapped by
`x ↦ mean + sqrt(variance) * x`. That is what makes it reparameterizable.

The summary gives the fold a whole `Built` at a call of `gaussian`, so the fold
never descends into the sampler's loop. The generated program calls the same
sampler at the primal parameters. It returns the draw with the reparameterized
tangent `mean' + (x - mean) * variance' / (2 * variance)`, which is the tangent
of `mean + sqrt(variance) * ε` written in the draw `x` rather than in `ε`, and
it carries the unit weight.

The summary's premises are the parameters' admissibility and the interchange of
the derivative with the standard Normal integral of the reparameterized loss.
The interchange is the Gaussian analogue of the uniform rule's premise, and it
is proved or left open, never discharged numerically.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Normal.ADEV

open Ch Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.AC
open Polar Polar.Family
open RePPL.Ag.Continuous RePPL.Ag.Continuous.ADEV
open Problib.Analysis.Real

/-- The standard Normal law. -/
noncomputable abbrev standardNormal : Measure borel := Normal.kernel Polar.standardParameters

/-- The sampler's law at every parameter tuple is the standard Normal pushed
through the affine finish. -/
@[trust_claim] theorem gaussian_affine (parameters : Normal.Typed) :
    gaussianMeaning.meaning.kernel (parameters, ()) =
      standardNormal.map (Normal.affineAt parameters) (Normal.affineAt_measurable parameters) := by
  have normalized := Kernel.loop_retry_eq_normalize
    (Interpretation.retryWeight (.real : FirstOrder .real) attemptMeaning)
    (Interpretation.retryWeight_measurable (.real : FirstOrder .real) attemptMeaning)
    (Interpretation.retryAccepted (.real : FirstOrder .real) attemptMeaning)
    (Interpretation.retry_conservative (.real : FirstOrder .real) attemptMeaning)
    (parameters, ()) (attempt_accepts (parameters, ()))
  have defined := Polar.sample_success_normalizable 0
  have pushed := (Measure.normalize_congr (sample_accepted 1 parameters)
    (sample_success_normalizable 0 parameters)
    (defined.map (pointMap parameters) (pointMap_measurable parameters))).trans
      ((Measure.normalize_map _ defined (pointMap parameters)
        (pointMap_measurable parameters)).trans
        (congrArg (fun measure : Measure (Space.product borel borel) =>
          measure.map (pointMap parameters) (pointMap_measurable parameters))
          (Polar.sample_standardPair 0)))
  have composed := Measure.map_comp Polar.standardPair Prod.fst (Normal.affineAt parameters)
    (Space.first_measurable borel borel) (Normal.affineAt_measurable parameters)
  refine (Interpretation.loopKernel_eq (.real : FirstOrder .real) attemptMeaning attempt_admitted
    attempt_accepts (parameters, ()) (attempt_accepts (parameters, ()))).trans
    (normalized.trans (pushed.trans (composed.symm.trans ?_)))
  exact congrArg (fun measure : Measure borel =>
    measure.map (Normal.affineAt parameters) (Normal.affineAt_measurable parameters))
    Polar.standardPair_first

/-! ### The reparameterized generated program -/

section Generated

variable {context : Ctx}

/-- The parameter jets: the mean's jet, and the variance's positive primal with
its real tangent. -/
abbrev ParameterJets : Ty := dualTy parameterType

/-- The primal parameters, read from the parameter jets bound at the head. -/
def primalParameters : (context, ParameterJets) ⊢ parameterType :=
  .pair (.fst (.fst (.var .head))) (.fst (.snd (.var .head)))

/-- The sampler's parameter, replaced by the primal parameters. -/
def primalSubstitution : RePPL.Ch.Substitution [parameterType] (ParameterJets :: context) :=
  fun boundVar => match boundVar with
    | .head => primalParameters
    | .tail boundVar => nomatch boundVar

/-- The draw's reparameterized tangent, read from the draw at the head and the
parameter jets below it: `mean' + (draw - mean) * variance' ⊘ (2 * variance)`.
The variance is positive, so the quotient is total. -/
def drawTangent : (context, ParameterJets, ℝ) ⊢ ℝ :=
  .realAdd (.snd (.fst (.var (.tail .head))))
    (.realDivPositive (.realMul (.realSub (.var .head) (.fst (.fst (.var (.tail .head)))))
        (.snd (.snd (.var (.tail .head)))))
      (.positiveMul (.positive ⟨2, by decide⟩) (.fst (.snd (.var (.tail .head))))))

/-- The generated return: the draw's jet at the unit weight. -/
def drawReturn : (context, ParameterJets, ℝ) ⊢ Jet × Jet :=
  .pair (.pair (.var .head) drawTangent) unitJet

/-- The primal parameter pair of the parameter jets. -/
abbrev primalOf (jets : ParameterJets.denote base) : Normal.Typed :=
  (jets.1.1, jets.2.1)

/-- The reparameterized jet of a draw at the parameter jets. -/
noncomputable def drawJet (jets : ParameterJets.denote base) (draw : selection.Carrier) :
    selection.Carrier × selection.Carrier :=
  (draw, add jets.1.2
    (div (mul (sub draw jets.1.1) jets.2.2) (mul (base.realLiteral 2) jets.2.1.val)))

/-- The generated return reads the draw's reparameterized jet at the unit
weight. -/
theorem drawReturn_eval (pure : Pure (drawReturn (context := context)))
    (point : selection.Carrier) (jets : ParameterJets.denote base)
    (rest : Env base (context)) :
    (drawReturn (context := context)).eval base pure (point, jets, rest) =
      (drawJet jets point, (base.realLiteral 1, base.realLiteral 0)) := rfl

variable (environment : FirstOrderContext context)

/-- The environment beneath the bound parameter jets. -/
abbrev jetEnvironment : FirstOrderContext (ParameterJets :: dualCtx context) :=
  FirstOrderContext.cons (dual_firstOrder parameterOrder) (dual_firstOrderContext environment)

noncomputable def primalEvidence :
    ValueEvidence (jetEnvironment environment) parameterOrder primalParameters :=
  (ValueEvidence.build? _ _ primalParameters).reconstruct (by repeat constructor)

theorem primalSubstitution_measurable :
    MeasurableSubstitution parameterEnvironment (jetEnvironment environment)
      primalSubstitution where
  pure := fun {ty} boundVar => match ty, boundVar with
    | _, .head => (primalEvidence environment).pure
    | _, .tail boundVar => nomatch boundVar
  measurable := fun {ty} boundVar => match ty, boundVar with
    | _, .head => (primalEvidence environment).measurable
    | _, .tail boundVar => nomatch boundVar

noncomputable def drawEvidence :
    ValueEvidence (FirstOrderContext.cons .real (jetEnvironment environment))
      (.product (dual_firstOrder (.real : FirstOrder (ty% ℝ))) jetFirstOrder) drawReturn :=
  (ValueEvidence.build? _ _ drawReturn).reconstruct (by repeat constructor)

/-- The generated program at a call of the sampler: bind the parameter jets,
draw from the same sampler at the primal parameters, and return the draw's
reparameterized jet at the unit weight. -/
@[trust_claim] noncomputable def generated (substitution : RePPL.Ch.Substitution [parameterType] context)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue (substitution .head))) :
    Generated environment (.real : FirstOrder (ty% ℝ)) where
  program := .bind (.ret (dualValue (substitution .head)))
    (.bind (gaussian.subst primalSubstitution) (.ret drawReturn))
  interpretation := Interpretation.bind (Interpretation.ret _ dualEvidence.measurable)
    (Interpretation.bind
      (gaussianMeaning.subst (jetEnvironment environment) primalSubstitution
        (primalSubstitution_measurable environment))
      (Interpretation.ret _ (drawEvidence environment).measurable))

end Generated

/-! ### The summary -/

/-- The reparameterization summary. A call of the sampler at measurable
parameters is sound against a loss when the parameters are admissible and the
derivative of the reparameterized expectation passes under the standard Normal
integral. The pointwise derivative the interchange names is the loss's tangent
at the draw's reparameterized jet. -/
@[trust_claim] theorem gaussian_sound {context : Ctx} (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Substitution [parameterType] context)
    (measurable : MeasurableSubstitution parameterEnvironment environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue (substitution .head)))
    (loss : Loss context (.real : FirstOrder (ty% ℝ)))
    (interchange : AlongRelated context loss.domain fun curve dualInput =>
      Admissible .two (substitution .head) (measurable.pure .head) (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw, family.integrand step draw = loss.value (curve step)
            (Normal.affineAt ((substitution .head).eval base (measurable.pure .head) (curve step))
              draw)) ∧
          DifferentiatesUnderIntegral family zero
            (fun draw =>
              let jets := (dualValue (substitution .head)).eval base dualEvidence.pure dualInput
              (loss.dual dualInput (drawJet jets (Normal.affineAt (primalOf jets) draw))).2)
            slope) :
    Sound (gaussianMeaning.subst environment substitution measurable)
      (generated environment substitution dualEvidence) loss := by
  intro curve dualInput related inside
  obtain ⟨admissible, family, slope, integrand, differentiates⟩ :=
    interchange curve dualInput related inside
  let jets := (dualValue (substitution .head)).eval base dualEvidence.pure dualInput
  have parametersRelated := dualValue_related (substitution .head) (measurable.pure .head)
    related admissible
  have atZero : (substitution .head).eval base (measurable.pure .head) (curve zero) =
      primalOf jets :=
    Prod.ext parametersRelated.1.1 parametersRelated.2.1
  have pointwise : ∀ draw, family.integrand zero draw =
      (loss.dual dualInput (drawJet jets (Normal.affineAt (primalOf jets) draw))).1 := by
    intro draw
    rw [integrand, atZero]
    have lineRelated := loss.related curve dualInput related inside _ _
      (line_related Euclidean.real (Normal.affineAt (primalOf jets) draw)
        (drawJet jets (Normal.affineAt (primalOf jets) draw)).2)
    have lineAt := (line_related (side := .two) Euclidean.real (Normal.affineAt (primalOf jets) draw)
      (drawJet jets (Normal.affineAt (primalOf jets) draw)).2).1
    exact (congrArg (loss.value (curve zero)) lineAt).symm.trans lineRelated.1
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, differentiates.2.2, ?_⟩
  · show HasRealIntegral (gaussianMeaning.meaning.kernel
      ((substitution .head).eval base (measurable.pure .head) (curve step), ())) _ _
    rw [gaussian_affine]
    exact Problib.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _ (loss.value_measurable (curve step))
      ((family.certified step).congr (integrand step))
  · change Problib.Inference.Derivative.Continuous.Estimates (((Meaning.ret (dualValue (substitution .head)) dualEvidence.measurable).bind
      ((gaussianMeaning.meaning.subst (jetEnvironment environment) primalSubstitution
        (primalSubstitution_measurable environment)).bind
          (Meaning.ret drawReturn (drawEvidence environment).measurable))).kernel dualInput)
      _ _ _ _
    rw [Meaning.ret_bind_apply, bind_return_apply]
    change Problib.Inference.Derivative.Continuous.Estimates ((gaussianMeaning.meaning.kernel (primalOf jets, ())).map _ _) _ _ _ _
    rw [gaussian_affine]
    erw [Measure.map_comp]
    rw [Problib.Inference.Derivative.Continuous.Estimates.map_iff _ _ _
      (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
    refine ⟨(family.certified zero).congr fun draw => ?_,
      differentiates.2.1.congr fun draw => ?_⟩
    · rw [drawReturn_eval]
      simp only [LossData.primalReadout]
      rw [Sound.unit_primal]
      exact pointwise draw
    · rw [drawReturn_eval]
      simp only [LossData.tangentReadout]
      rw [Sound.unit_primal, Sound.unit_tangent]

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution a call `gaussian argument` elaborates to. -/
abbrev callSubstitution (argument : context ⊢ parameterType) :
    RePPL.Ch.Substitution [parameterType] context :=
  RePPL.Ch.Substitution.comp (RePPL.Ch.Substitution.lift Surface.closedSubstitution)
    (RePPL.Ch.Substitution.single argument)

/-- A call's substitution is measurable when its argument is. -/
@[trust_claim] theorem callSubstitution_measurable (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType) (evidence : ValueEvidence environment parameterOrder argument) :
    MeasurableSubstitution parameterEnvironment environment (callSubstitution argument) where
  pure := fun {ty} boundVar => match ty, boundVar with
    | _, .head => evidence.pure
    | _, .tail boundVar => nomatch boundVar
  measurable := fun {ty} boundVar => match ty, boundVar with
    | _, .head => evidence.measurable
    | _, .tail boundVar => nomatch boundVar

/-- The summary at a call site: a whole `Built` for `gaussian argument`, from
the argument's evidence, its dual's evidence, and the summary's premises, which
need hold only along related curves that stay in the loss's domain near zero. -/
@[church, trust_claim]
noncomputable def gaussianCall (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType) (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue argument))
    (loss : Loss context (.real : FirstOrder (ty% ℝ)))
    (interchange : AlongRelated context loss.domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw, family.integrand step draw = loss.value (curve step)
            (Normal.affineAt (argument.eval base evidence.pure (curve step)) draw)) ∧
          DifferentiatesUnderIntegral family zero
            (fun draw =>
              let jets := (dualValue argument).eval base dualEvidence.pure dualInput
              (loss.dual dualInput (drawJet jets (Normal.affineAt (primalOf jets) draw))).2)
            slope) :
    Built environment (.real : FirstOrder .real) (gaussian.subst (callSubstitution argument)) loss where
  interpretation := gaussianMeaning.subst environment (callSubstitution argument)
    (callSubstitution_measurable environment argument evidence)
  generated := generated environment (callSubstitution argument) dualEvidence
  sound := gaussian_sound environment (callSubstitution argument)
    (callSubstitution_measurable environment argument evidence) dualEvidence loss interchange

end Call

/-! ### The identity loss at a fixed variance -/

/-- An affine reading of the standard Normal has its offset as its mean. -/
@[trust_claim] theorem affine_mean (offset scale : selection.Carrier) :
    HasRealIntegral standardNormal (fun draw => add offset (mul scale draw)) offset := by
  have constant : HasRealIntegral standardNormal (fun _ => offset) offset :=
    ⟨IntegralParts.const (Problib.Analysis.Gaussian.law_isProbability zero one)
      offset, IntegralParts.const_value _ offset⟩
  have sum := constant.add
    ((Problib.Analysis.Gaussian.mean_expectation zero one one_positive).smul scale)
  rw [mul_zero, add_zero] at sum
  exact sum

/-- The interchange premise of `gaussianCall` holds for the identity loss on a
domain whenever the variance stays fixed along every related curve that stays
in the domain near zero. The variance's tangent is then zero, so the draw's
tangent is the mean's at every draw, and both the expectation and its
derivative are the mean's. -/
@[trust_claim] theorem identity_interchange {context : Ctx} (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType) (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (fixed : AlongRelated context domain fun curve _ =>
      ∀ step, (argument.eval base evidence.pure (curve step)).2 =
        (argument.eval base evidence.pure (curve zero)).2) :
    AlongRelated context (Loss.identity context domain).domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw, family.integrand step draw =
            (Loss.identity context domain).value (curve step)
              (Normal.affineAt (argument.eval base evidence.pure (curve step)) draw)) ∧
          DifferentiatesUnderIntegral family zero
            (fun draw =>
              let jets := (dualValue argument).eval base dualEvidence.pure dualInput
              ((Loss.identity context domain).dual dualInput
                (drawJet jets (Normal.affineAt (primalOf jets) draw))).2)
            slope := by
  intro curve dualInput related inside
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  let variance := (argument.eval base evidence.pure (curve zero)).2.val
  have argumentRelated := dualValue_related argument evidence.pure related
    (admissible curve dualInput related inside)
  have constant : (fun step => (argument.eval base evidence.pure (curve step)).2.val) =
      fun _ => variance :=
    funext fun step => congrArg Subtype.val (fixed curve dualInput related inside step)
  have still : jets.2.2 = zero := by
    have unmoved := argumentRelated.2.2
    rw [constant] at unmoved
    exact HasDerivative.unique unmoved (hasDerivative_const variance zero)
  have tangent : ∀ draw : selection.Carrier,
      (drawJet jets (Normal.affineAt (primalOf jets) draw)).2 = jets.1.2 := by
    intro draw
    show add jets.1.2 (div (mul _ jets.2.2) _) = _
    rw [still, mul_zero, zero_div, add_zero]
  let family : IntegralFamily standardNormal :=
    { integrand := fun step draw =>
        Normal.affineAt (argument.eval base evidence.pure (curve step)) draw
      value := fun step => (argument.eval base evidence.pure (curve step)).1
      certified := fun _ => affine_mean _ _ }
  refine ⟨admissible curve dualInput related inside, family, jets.1.2, fun _ _ => rfl,
    fun draw => ?_, ?_, argumentRelated.1.2⟩
  · have same : (fun step => family.integrand step draw) = fun step =>
        add (argument.eval base evidence.pure (curve step)).1
          (mul (realFunction .sqrt variance) draw) :=
      funext fun step => by
        show add (argument.eval base evidence.pure (curve step)).1
          (mul (realFunction .sqrt (argument.eval base evidence.pure (curve step)).2.val) draw) = _
        rw [fixed curve dualInput related inside step]
    have moving := hasDerivative_add argumentRelated.1.2
      (hasDerivative_const (mul (realFunction .sqrt variance) draw) zero)
    rw [add_zero] at moving
    show HasDerivative (fun step => family.integrand step draw) zero
      (drawJet jets (Normal.affineAt (primalOf jets) draw)).2
    rw [same, tangent draw]
    exact moving
  · have constantMean : HasRealIntegral standardNormal (fun _ => jets.1.2) jets.1.2 :=
      ⟨IntegralParts.const (Problib.Analysis.Gaussian.law_isProbability zero one)
        _, IntegralParts.const_value _ _⟩
    exact constantMean.congr fun draw => (tangent draw).symm

/-- The summary at a call against the identity loss on a domain, at a fixed
variance: `gaussianCall` with its interchange discharged by
`identity_interchange`. What is left is the argument's admissibility and the
variance's fixedness along related curves that stay in the domain near zero.
Both hold by computation when the variance is closed in the argument. -/
@[church, trust_claim]
noncomputable def gaussianCallIdentity {context : Ctx} (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType) (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (fixed : AlongRelated context domain fun curve _ =>
      ∀ step, (argument.eval base evidence.pure (curve step)).2 =
        (argument.eval base evidence.pure (curve zero)).2) :
    Built environment (.real : FirstOrder (ty% ℝ)) (gaussian.subst (callSubstitution argument))
      (Loss.identity context domain) :=
  gaussianCall environment argument evidence dualEvidence (Loss.identity context domain)
    (identity_interchange environment argument evidence dualEvidence domain admissible fixed)

/-! ### The identity loss at a moving variance -/

/-- The reparameterized tangent's variance term, written in the draw, is the
root's slope times the variance's tangent, scaling the standard draw. -/
private theorem scaled_tangent (root draw tangent two : selection.Carrier)
    (rootNonzero : root ≠ zero) (twoNonzero : two ≠ zero) :
    div (mul (mul root draw) tangent) (mul two (mul root root)) =
      mul (mul (inverse (mul two root)) tangent) draw := by
  have squareNonzero : mul root root ≠ zero := fun vanished =>
    (mul_eq_zero_iff.mp vanished).elim rootNonzero rootNonzero
  rw [div_eq_mul_inverse, inverse_mul twoNonzero squareNonzero, inverse_mul rootNonzero rootNonzero,
    inverse_mul twoNonzero rootNonzero]
  calc mul (mul (mul root draw) tangent)
        (mul (inverse two) (mul (inverse root) (inverse root)))
      = mul (mul root (inverse root))
          (mul (mul (mul (inverse two) (inverse root)) tangent) draw) := by ac_rfl
    _ = _ := by rw [mul_inverse_cancel rootNonzero, one_mul]

/-- The interchange premise of `gaussianCall` holds for the identity loss on a
domain. The variance is positive by its type, and it may move. The draw
`mean + sqrt(variance) * ε` then differentiates to `mean' + c * ε`, where `c` is
the root's slope times the variance's tangent, which is the reparameterized
tangent written in `ε`. Its standard Normal mean is `mean'` by `affine_mean`,
and the expectation is the mean, whose derivative is `mean'` too. -/
@[trust_claim] theorem identity_interchange_positive {context : Ctx} (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType) (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero)) :
    AlongRelated context (Loss.identity context domain).domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw, family.integrand step draw =
            (Loss.identity context domain).value (curve step)
              (Normal.affineAt (argument.eval base evidence.pure (curve step)) draw)) ∧
          DifferentiatesUnderIntegral family zero
            (fun draw =>
              let jets := (dualValue argument).eval base dualEvidence.pure dualInput
              ((Loss.identity context domain).dual dualInput
                (drawJet jets (Normal.affineAt (primalOf jets) draw))).2)
            slope := by
  intro curve dualInput related inside
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  have argumentRelated := dualValue_related argument evidence.pure related
    (admissible curve dualInput related inside)
  have startValue : (argument.eval base evidence.pure (curve zero)).2.val = jets.2.1.val :=
    congrArg Subtype.val argumentRelated.2.1
  have rootPositive : lt zero (realFunction .sqrt jets.2.1.val) :=
    (base.positiveSqrt jets.2.1).property
  have rootSquare :
      jets.2.1.val = mul (realFunction .sqrt jets.2.1.val) (realFunction .sqrt jets.2.1.val) := by
    have squared := congrArg NNReal.toReal
      (Problib.Analysis.sqrt_square (NNReal.ofReal jets.2.1.val))
    rw [NNReal.toReal_mul, NNReal.toReal_ofReal jets.2.1.property.1] at squared
    exact squared.symm
  let scale := mul (realFnSlope .sqrt jets.2.1.val) jets.2.2
  have tangent : ∀ draw : selection.Carrier,
      (drawJet jets (Normal.affineAt (primalOf jets) draw)).2 = add jets.1.2 (mul scale draw) := by
    intro draw
    show add jets.1.2 (div (mul (sub (add jets.1.1 (mul (realFunction .sqrt jets.2.1.val) draw))
      jets.1.1) jets.2.2) (mul (base.realLiteral 2) jets.2.1.val)) = _
    rw [add_sub_self]
    conv => lhs; arg 2; arg 2; arg 2; rw [rootSquare]
    rw [scaled_tangent _ _ _ (base.realLiteral 2)
      (positive_iff_nonnegative_and_nonzero.mp rootPositive).2 ofRat_two_nonzero]
    rfl
  let family : IntegralFamily standardNormal :=
    { integrand := fun step draw =>
        Normal.affineAt (argument.eval base evidence.pure (curve step)) draw
      value := fun step => (argument.eval base evidence.pure (curve step)).1
      certified := fun _ => affine_mean _ _ }
  refine ⟨admissible curve dualInput related inside, family, jets.1.2, fun _ _ => rfl,
    fun draw => ?_, ?_, argumentRelated.1.2⟩
  · have root : HasDerivative
        (fun step => realFunction .sqrt (argument.eval base evidence.pure (curve step)).2.val) zero
        (mul (realFnSlope .sqrt (argument.eval base evidence.pure (curve zero)).2.val) jets.2.2) :=
      hasDerivative_comp (real_fn_hasDerivative (function := .sqrt)
        (argument.eval base evidence.pure (curve zero)).2.property) argumentRelated.2.2
    rw [startValue] at root
    have scaled := hasDerivative_mul root (hasDerivative_const draw zero)
    rw [mul_zero, add_zero] at scaled
    have moving := hasDerivative_add argumentRelated.1.2 scaled
    show HasDerivative (fun step => family.integrand step draw) zero
      (drawJet jets (Normal.affineAt (primalOf jets) draw)).2
    rw [tangent draw]
    exact moving
  · exact (affine_mean jets.1.2 scale).congr fun draw => (tangent draw).symm

/-- The summary at a call against the identity loss on a domain, with a moving
variance: `gaussianCall` with its interchange discharged by
`identity_interchange_positive`. What is left is the argument's admissibility
along related curves that stay in the domain near zero. -/
@[church, trust_claim]
noncomputable def gaussianCallPositive {context : Ctx} (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType) (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment) (dual_firstOrder parameterOrder)
      (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero)) :
    Built environment (.real : FirstOrder (ty% ℝ)) (gaussian.subst (callSubstitution argument))
      (Loss.identity context domain) :=
  gaussianCall environment argument evidence dualEvidence (Loss.identity context domain)
    (identity_interchange_positive environment argument evidence dualEvidence domain admissible)

end RePPL.Distributions.Normal.ADEV
