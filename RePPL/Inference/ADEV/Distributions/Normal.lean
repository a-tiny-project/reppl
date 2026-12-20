module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Polar.Reading
public import RePPL.Inference.ADEV.Plan
import RePPL.Inference.Density.Registry
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Distributions.Normal

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.AC
open RePPL.Distributions RePPL.Distributions.Normal
open Polar Polar.Proposal Polar.Family.Kernel
open RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Dual RePPL.Inference.ADEV.Plan RePPL.Inference.ADEV.Rules
open Probability.Analysis.Real

/-- The standard Normal law. -/
noncomputable abbrev standardNormal : Measure borel := Standard.standardNormal

/-- The sampler's law is the affine image of the standard Normal. -/
@[trust_claim] theorem gaussian_affine (parameters : Normal.Typed) :
    Reading.gaussianReading.kernel (parameters, ()) =
      standardNormal.map (fun draw => Carrier.Stock.Real.realLift (Affine.affineAt parameters draw))
        (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
          (Affine.affineAt_measurable parameters)) := by
  rw [gaussian_kernel_at Reading.gaussianReading parameters,
    ← Affine.affine_law (Normal.decode parameters)]
  exact Measure.map_comp _ _ _ _ _

section Generated

variable {context : Ctx}

/-! ### The reparameterized generated program -/

/-- The parameter jets: the mean's jet, and the variance's positive primal with
its real tangent. -/
abbrev ParameterJets : Ty := dualTy parameterType

/-- The primal parameters, read from the parameter jets bound at the head. -/
def primalParameters : (context, ParameterJets) ⊢ parameterType := ch% jets ⊢ (jets.1.1, jets.2.1)

/-- The sampler's parameter, replaced by the primal parameters. -/
def primalSubstitution :
    RePPL.Ch.Syntax.Binding.Substitution [parameterType] (ParameterJets :: context) :=
  fun boundVar =>
    match boundVar with
    | .head => primalParameters
    | .tail boundVar => nomatch boundVar

/-- The draw's reparameterized tangent, read from the draw at the head and the
parameter jets below it: `mean' + (draw - mean) * variance' ⊘ (2 * variance)`.
The variance is positive, so the quotient is total. -/
def drawTangent : (context, ParameterJets, ℝ) ⊢ ℝ :=
  ch% jets, draw ⊢ jets.1.2 + (draw - jets.1.1) * jets.2.2 / ((2 : ℝ>0) * jets.2.1)

/-- The generated return: the draw's jet at the unit weight. -/
def drawReturn : (context, ParameterJets, ℝ) ⊢ Jet × Jet :=
  ch% jets, draw ⊢ ((draw, drawTangent), unitJet)

/-- The primal parameter pair of the parameter jets. -/
abbrev primalOf (jets : ParameterJets.denote base) : Normal.Typed := (jets.1.1, jets.2.1)

/-- The reparameterized jet of a draw at the parameter jets. -/
noncomputable def drawJet (jets : ParameterJets.denote base) (draw : selection.Carrier) :
    Jet.denote base :=
  (Carrier.Stock.Real.realLift draw,
    Carrier.Stock.Real.realLift (add jets.1.2.val
      (div (mul (sub draw jets.1.1.val) jets.2.2.val) (mul (selection.ofRat 2) jets.2.1.val))))

/-- The generated return reads the draw's reparameterized jet at the unit
weight. -/
theorem drawReturn_eval (pure : Pure (drawReturn (context := context))) (point : base.Refined .all)
    (jets : ParameterJets.denote base) (rest : Env base (context)) :
    (drawReturn (context := context)).eval base pure (point, jets, rest) =
      (drawJet jets point.val,
        (Carrier.Stock.Real.realLift (selection.ofRat 1),
          Carrier.Stock.Real.realLift (selection.ofRat 0))) := by
  simp only [drawReturn, drawTangent, unitJet, drawJet, phrase_eval, Var.get] <;> rfl

/-- The primal substitution reads the primal pair of the parameter jets. -/
theorem primalSubstitution_eval {pure} (jets : ParameterJets.denote base)
    (rest : Env base context) :
    Substitution.eval base (primalSubstitution (context := context)) pure (jets, rest) =
      (primalOf jets, ()) := by
  simp only [Substitution.eval, Env.tabulate]
  change (Phrase.eval base (primalParameters (context := context)) _ (jets, rest), ()) = _
  simp only [primalParameters, phrase_eval, Var.get]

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
  pure := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => (primalEvidence environment).pure
    | _, .tail boundVar => nomatch boundVar
  measurable := fun {ty} boundVar =>
    match ty, boundVar with
    | _, .head => (primalEvidence environment).measurable
    | _, .tail boundVar => nomatch boundVar

noncomputable def drawEvidence :
    ValueEvidence (FirstOrderContext.cons (.real .all) (jetEnvironment environment))
      (.product (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))) jetFirstOrder) drawReturn :=
  (ValueEvidence.build? _ _ drawReturn).reconstruct (by repeat constructor)

/-- The generated Gaussian draw carries actual image safety from the
primal parameter evidence. -/
theorem drawReading :
    FirstOrderInterpretation (jetEnvironment environment) (.real .all)
      (gaussian.subst primalSubstitution) :=
  Reading.gaussianReading.subst (jetEnvironment environment) primalSubstitution (fun boundVar =>
    Meaning.Safe.of_pure ((primalSubstitution_measurable environment).pure boundVar) _)

/-- The draw followed by its pure jet return. -/
theorem drawnReading :
    FirstOrderInterpretation (jetEnvironment environment)
      (.product (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))) jetFirstOrder)
      (.bind (gaussian.subst primalSubstitution) (.ret drawReturn)) :=
  FirstOrderInterpretation.bind (drawReading environment)
    (FirstOrderInterpretation.ret (drawEvidence environment).pure)

/-- The generated program at a call of the sampler: bind the parameter jets,
draw from the same sampler at the primal parameters, and return the draw's
reparameterized jet at the unit weight. -/
@[trust_claim] noncomputable def generated
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [parameterType] context)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue (substitution .head))) :
    Generated environment (.real .all : FirstOrder (ty% ℝ)) where
  program :=
    ch% do
      let jets ← pure (dualValue (substitution .head))
      let draw ← gaussian.subst primalSubstitution
      return drawReturn
  interpretation := FirstOrderInterpretation.bind
    (FirstOrderInterpretation.ret (o := dual_firstOrder parameterOrder) (value := _)
      dualEvidence.pure)
    (drawnReading environment)

end Generated

/-! ### The summary -/

/-- The reparameterization summary. A call of the sampler at measurable
parameters is sound against a loss when the parameters are admissible and the
derivative of the reparameterized expectation passes under the standard Normal
integral. The pointwise derivative the interchange names is the loss's tangent
at the draw's reparameterized jet. -/
@[trust_claim] theorem gaussian_sound {context : Ctx} (environment : FirstOrderContext context)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [parameterType] context)
    (measurable : MeasurableSubstitution parameterEnvironment environment substitution)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue (substitution .head)))
    (loss : Loss context (.real .all : FirstOrder (ty% ℝ)))
    (interchange : AlongRelated context loss.domain fun curve dualInput =>
      Admissible .two (substitution .head) (measurable.pure .head) (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                loss.value (curve step)
                  (Carrier.Stock.Real.realLift (Affine.affineAt
                    ((substitution .head).eval base (measurable.pure .head) (curve step)) draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := (dualValue (substitution .head)).eval base dualEvidence.pure dualInput
                (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).2)
              slope) :
    Sound
      (Reading.gaussianReading.subst environment substitution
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
    Prod.ext (Subtype.ext parametersRelated.1.1) (Subtype.ext parametersRelated.2.1)
  have pointwise : ∀ draw,
      family.integrand zero draw =
        (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).1 := by
    intro draw
    rw [integrand, atZero]
    have lineRelated := loss.related curve dualInput related inside _ _
      (line_related Euclidean.real
        (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
        (drawJet jets (Affine.affineAt (primalOf jets) draw)).2)
    have lineAt :=
      (line_related (side := .two) Euclidean.real
        (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
        (drawJet jets (Affine.affineAt (primalOf jets) draw)).2).1
    exact (congrArg (loss.value (curve zero)) (Subtype.ext lineAt)).symm.trans lineRelated.1
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, differentiates.2.2, ?_⟩
  · change HasRealIntegral
      ((Reading.gaussianReading.subst environment substitution
      (fun boundVar => Meaning.Safe.of_pure (measurable.pure boundVar) _)).kernel (curve step))
      (loss.value (curve step)) (family.value step)
    erw [FirstOrderInterpretation.kernel_subst_apply _ Reading.gaussianReading measurable.pure
      (fun boundVar => Meaning.Safe.of_pure (measurable.pure boundVar) _)]
    change HasRealIntegral (Reading.gaussianReading.kernel
      ((substitution .head).eval base (measurable.pure .head) (curve step), ())) _ _
    rw [gaussian_affine]
    exact Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
      (loss.value_measurable (curve step)) ((family.certified step).congr (integrand step))
  · simp only [generated]
    erw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder parameterOrder) dualEvidence.pure
        (k := drawnReading environment),
      bind_return_apply (.real .all) drawReturn (drawEvidence environment).pure,
      FirstOrderInterpretation.kernel_subst_apply _ Reading.gaussianReading
        (primalSubstitution_measurable environment).pure
        (fun boundVar => Meaning.Safe.of_pure
          ((primalSubstitution_measurable environment).pure boundVar) _)]
    erw [primalSubstitution_eval]
    change Probability.Inference.Derivative.Continuous.Estimates ((Reading.gaussianReading.kernel (primalOf jets, ())).map _ _) _ _ _ _
    rw [gaussian_affine]
    erw [Measure.map_comp]
    rw [Probability.Inference.Derivative.Continuous.Estimates.map_iff _ _ _
        (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
    refine ⟨(family.certified zero).congr fun draw => ?_, differentiates.2.1.congr fun draw => ?_⟩
    · rw [drawReturn_eval]
      simp only [LossData.primalReadout]
      simp only [Carrier.Stock.Real.realLift, ofRat_one, mul_one]
      exact pointwise draw
    · rw [drawReturn_eval]
      simp only [LossData.tangentReadout]
      simp only [Carrier.Stock.Real.realLift, ofRat_one, ofRat_zero, mul_one, mul_zero, add_zero]
      rfl

section Call

variable {context : Ctx}

/-! ### Calls -/

@[church, trust_claim]
noncomputable def gaussianCall (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (loss : Loss context (.real .all : FirstOrder (ty% ℝ)))
    (interchange : AlongRelated context loss.domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                loss.value (curve step)
                  (Carrier.Stock.Real.realLift
                    (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := (dualValue argument).eval base dualEvidence.pure dualInput
                (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).2)
              slope) :
    Built environment (.real .all : FirstOrder (.real .all))
      (ch% gaussian argument : Code context .prob (.real .all)) loss where
  interpretation := Reading.gaussianReading.subst environment (Reading.callSubstitution argument)
    (fun boundVar =>
      Meaning.Safe.of_pure
        ((Reading.callSubstitution_measurable environment argument evidence).pure boundVar) _)
  generated := generated environment (Reading.callSubstitution argument) dualEvidence
  sound := gaussian_sound environment (Reading.callSubstitution argument)
    (Reading.callSubstitution_measurable environment argument evidence) dualEvidence loss
    interchange

end Call

/-! ### The identity loss at a fixed variance -/

/-- An affine reading of the standard Normal has its offset as its mean. -/
@[trust_claim] theorem affine_mean (offset scale : selection.Carrier) :
    HasRealIntegral standardNormal (fun draw => add offset (mul scale draw)) offset := by
  have constant : HasRealIntegral standardNormal (fun _ => offset) offset :=
    ⟨IntegralParts.const (Probability.Analysis.Gaussian.law_isProbability zero one) offset,
      IntegralParts.const_value _ offset⟩
  have sum :=
    constant.add ((Probability.Analysis.Gaussian.mean_expectation zero one one_positive).smul scale)
  rw [mul_zero, add_zero] at sum
  exact sum

/-- The interchange premise of `gaussianCall` holds for the identity loss on a
domain whenever the variance stays fixed along every related curve that stays
in the domain near zero. The variance's tangent is then zero, so the draw's
tangent is the mean's at every draw, and both the expectation and its
derivative are the mean's. -/
@[trust_claim] theorem identity_interchange {context : Ctx}
    (environment : FirstOrderContext context) (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (fixed : AlongRelated context domain fun curve _ =>
      ∀ step,
        (argument.eval base evidence.pure (curve step)).2 =
          (argument.eval base evidence.pure (curve zero)).2) :
    AlongRelated context (Loss.identity context domain).domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                (Loss.identity context domain).value (curve step)
                  (Carrier.Stock.Real.realLift
                    (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := (dualValue argument).eval base dualEvidence.pure dualInput
                ((Loss.identity context domain).dual dualInput
                  (drawJet jets (Affine.affineAt (primalOf jets) draw))).2) slope := by
  intro curve dualInput related inside
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  let variance := (argument.eval base evidence.pure (curve zero)).2.val
  have argumentRelated :=
    dualValue_related argument evidence.pure related (admissible curve dualInput related inside)
  have constant : (fun step => (argument.eval base evidence.pure (curve step)).2.val) =
      fun _ => variance := funext fun step =>
    congrArg Subtype.val (fixed curve dualInput related inside step)
  have still : jets.2.2.val = zero := by
    have unmoved := argumentRelated.2.2
    rw [constant] at unmoved
    exact HasDerivative.unique unmoved (hasDerivative_const variance zero)
  have tangent : ∀ draw : selection.Carrier,
      (drawJet jets (Affine.affineAt (primalOf jets) draw)).2.val = jets.1.2.val := by
    intro draw
    show add jets.1.2.val (div (mul _ jets.2.2.val) _) = _
    rw [still, mul_zero, zero_div, add_zero]
  let family : IntegralFamily standardNormal :=
    { integrand := fun step draw =>
        Affine.affineAt (argument.eval base evidence.pure (curve step)) draw
      value := fun step => (argument.eval base evidence.pure (curve step)).1.val
      certified := fun _ => affine_mean _ _ }
  refine ⟨admissible curve dualInput related inside, family, jets.1.2.val, fun _ _ => rfl,
    fun draw => ?_, ?_, argumentRelated.1.2⟩
  · have same : (fun step => family.integrand step draw) =
        fun step =>
          add (argument.eval base evidence.pure (curve step)).1.val
            (mul ((Probability.Analysis.sqrt (NNReal.ofReal variance)).val) draw) :=
      funext fun step => by
        show add (argument.eval base evidence.pure (curve step)).1.val
            (mul
              (Probability.Analysis.sqrt
                (NNReal.ofReal (argument.eval base evidence.pure (curve step)).2.val)).val
              draw) = _
        rw [fixed curve dualInput related inside step]
    have moving := hasDerivative_add argumentRelated.1.2
      (hasDerivative_const (mul ((Probability.Analysis.sqrt (NNReal.ofReal variance)).val) draw)
        zero)
    rw [add_zero] at moving
    show HasDerivative (fun step => family.integrand step draw) zero
      (drawJet jets (Affine.affineAt (primalOf jets) draw)).2.val
    rw [same, tangent draw]
    exact moving
  · have constantMean : HasRealIntegral standardNormal (fun _ => jets.1.2.val) jets.1.2.val :=
      ⟨IntegralParts.const (Probability.Analysis.Gaussian.law_isProbability zero one) _,
        IntegralParts.const_value _ _⟩
    exact constantMean.congr fun draw => (tangent draw).symm

@[church, trust_claim]
noncomputable def gaussianCallIdentity {context : Ctx} (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (fixed : AlongRelated context domain fun curve _ =>
      ∀ step,
        (argument.eval base evidence.pure (curve step)).2 =
          (argument.eval base evidence.pure (curve zero)).2) :
    Built environment (.real .all : FirstOrder (ty% ℝ))
      (ch% gaussian argument : Code context .prob (.real .all)) (Loss.identity context domain) :=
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
  calc
    mul (mul (mul root draw) tangent) (mul (inverse two) (mul (inverse root) (inverse root))) =
      mul (mul root (inverse root))
        (mul (mul (mul (inverse two) (inverse root)) tangent) draw) := by ac_rfl
    _ = _ := by rw [mul_inverse_cancel rootNonzero, one_mul]

/-- The reparameterized tangent of a draw at the affine point, written in the
standard draw: the mean's tangent plus the root's slope times the variance's
tangent, scaling the draw. -/
theorem drawJet_affine_tangent (jets : ParameterJets.denote base) (draw : selection.Carrier) :
    (drawJet jets (Affine.affineAt (primalOf jets) draw)).2.val =
      add jets.1.2.val
        (mul
          (mul
            (inverse (mul (selection.ofRat 2)
              (Probability.Analysis.sqrt (NNReal.ofReal jets.2.1.val)).val))
            jets.2.2.val)
          draw) := by
  have rootPositive : lt zero ((Probability.Analysis.sqrt (NNReal.ofReal jets.2.1.val)).val) :=
    Probability.Analysis.sqrt_positive _ (by
      change lt zero (NNReal.toReal (NNReal.ofReal jets.2.1.val))
      rw [NNReal.toReal_ofReal jets.2.1.property.1]
      exact jets.2.1.property)
  have rootSquare : jets.2.1.val =
      mul ((Probability.Analysis.sqrt (NNReal.ofReal jets.2.1.val)).val)
        ((Probability.Analysis.sqrt (NNReal.ofReal jets.2.1.val)).val) := by
    have squared :=
      congrArg NNReal.toReal (Probability.Analysis.sqrt_square (NNReal.ofReal jets.2.1.val))
    rw [NNReal.toReal_mul, NNReal.toReal_ofReal jets.2.1.property.1] at squared
    exact squared.symm
  show add jets.1.2.val
      (div
        (mul
          (sub
            (add jets.1.1.val
              (mul ((Probability.Analysis.sqrt (NNReal.ofReal jets.2.1.val)).val) draw))
            jets.1.1.val)
          jets.2.2.val)
        (mul (selection.ofRat 2) jets.2.1.val)) = _
  rw [add_sub_self]
  conv => lhs; arg 2; arg 2; arg 2; rw [rootSquare]
  rw [scaled_tangent _ _ _ (selection.ofRat 2)
      (positive_iff_nonnegative_and_nonzero.mp rootPositive).2 ofRat_two_nonzero]

/-- The affine draw along a related curve is related to its reparameterized
jet. The draw `mean + sqrt(variance) * ε` moves at `mean' + c * ε`, where `c` is
the root's slope times the variance's tangent, and that is `drawJet`'s tangent
`mean' + (x - mean) * variance' / (2 * variance)` written in `ε`. -/
@[trust_claim] theorem affine_related {context : Ctx} {environment : FirstOrderContext context}
    (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (related : EnvRelated .two context curve dualInput)
    (admissible : Admissible .two argument evidence.pure (curve zero)) (draw : selection.Carrier) :
    Related .two (ty% ℝ)
      (fun step =>
        Carrier.Stock.Real.realLift
          (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))
      (drawJet ((dualValue argument).eval base dualEvidence.pure dualInput)
        (Affine.affineAt (primalOf ((dualValue argument).eval base dualEvidence.pure dualInput))
          draw)) := by
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  have argumentRelated := dualValue_related argument evidence.pure related admissible
  have atZero : argument.eval base evidence.pure (curve zero) = primalOf jets :=
    Prod.ext (Subtype.ext argumentRelated.1.1) (Subtype.ext argumentRelated.2.1)
  have startValue : (argument.eval base evidence.pure (curve zero)).2.val = jets.2.1.val :=
    argumentRelated.2.1
  have root : HasDerivative
      (fun step =>
        (Probability.Analysis.sqrt
          (NNReal.ofReal (argument.eval base evidence.pure (curve step)).2.val)).val)
      zero
      (mul
        (inverse (mul (selection.ofRat 2)
          (Probability.Analysis.sqrt
            (NNReal.ofReal (argument.eval base evidence.pure (curve zero)).2.val)).val))
        jets.2.2.val) := by
    simpa only [one_add_one, jets] using hasDerivative_comp
      (Probability.Analysis.sqrt_hasDerivative (argument.eval base evidence.pure (curve zero)).2.val
        (argument.eval base evidence.pure (curve zero)).2.property)
      argumentRelated.2.2
  rw [startValue] at root
  have scaled := hasDerivative_mul root (hasDerivative_const draw zero)
  rw [mul_zero, add_zero] at scaled
  have moving := hasDerivative_add argumentRelated.1.2 scaled
  refine ⟨?_, ?_⟩
  · show (Carrier.Stock.Real.realLift
        (Affine.affineAt (argument.eval base evidence.pure (curve zero)) draw)).val =
      (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw)).val
    rw [atZero]
  · show HasDerivative
      (fun step => Affine.affineAt (argument.eval base evidence.pure (curve step)) draw) zero
      (drawJet jets (Affine.affineAt (primalOf jets) draw)).2.val
    rw [drawJet_affine_tangent]
    exact moving

/-- The interchange premise of `gaussianCall` holds for the identity loss on a
domain. The variance is positive by its type, and it may move. The draw
`mean + sqrt(variance) * ε` then differentiates to `mean' + c * ε`, where `c` is
the root's slope times the variance's tangent, which is the reparameterized
tangent written in `ε`. Its standard Normal mean is `mean'` by `affine_mean`,
and the expectation is the mean, whose derivative is `mean'` too. -/
@[trust_claim] theorem identity_interchange_positive {context : Ctx}
    (environment : FirstOrderContext context) (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero)) :
    AlongRelated context (Loss.identity context domain).domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                (Loss.identity context domain).value (curve step)
                  (Carrier.Stock.Real.realLift
                    (Affine.affineAt (argument.eval base evidence.pure (curve step)) draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := (dualValue argument).eval base dualEvidence.pure dualInput
                ((Loss.identity context domain).dual dualInput
                  (drawJet jets (Affine.affineAt (primalOf jets) draw))).2) slope := by
  intro curve dualInput related inside
  let jets := (dualValue argument).eval base dualEvidence.pure dualInput
  have argumentRelated :=
    dualValue_related argument evidence.pure related (admissible curve dualInput related inside)
  let family : IntegralFamily standardNormal :=
    { integrand := fun step draw =>
        Affine.affineAt (argument.eval base evidence.pure (curve step)) draw
      value := fun step => (argument.eval base evidence.pure (curve step)).1.val
      certified := fun _ => affine_mean _ _ }
  refine ⟨admissible curve dualInput related inside, family, jets.1.2.val, fun _ _ => rfl,
    fun draw => ?_, ?_, argumentRelated.1.2⟩
  · exact (affine_related argument evidence dualEvidence related
      (admissible curve dualInput related inside) draw).2
  · exact (affine_mean jets.1.2.val _).congr fun draw => (drawJet_affine_tangent jets draw).symm

@[church, trust_claim]
noncomputable def gaussianCallPositive {context : Ctx} (environment : FirstOrderContext context)
    (argument : context ⊢ parameterType)
    (evidence : ValueEvidence environment parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder parameterOrder) (dualValue argument))
    (domain : Env base context → Prop)
    (admissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero)) :
    Built environment (.real .all : FirstOrder (ty% ℝ))
      (ch% gaussian argument : Code context .prob (.real .all)) (Loss.identity context domain) :=
  gaussianCall environment argument evidence dualEvidence (Loss.identity context domain)
    (identity_interchange_positive environment argument evidence dualEvidence domain admissible)

section Law

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad

theorem primalParameters_pure {context : Ctx} :
    Pure (primalParameters (context := context)) := rfl

theorem drawReturn_pure {context : Ctx} :
    Pure (drawReturn (context := context)) := rfl

theorem primalSubstitution_safe {context : Ctx} :
    ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
      Safe (primalSubstitution (context := context) boundVar) Measure.Set.univ
  | _, .head => Safe.of_pure primalParameters_pure Measure.Set.univ
  | _, .tail boundVar => nomatch boundVar

theorem callSubstitution_safe {context : Ctx} (argument : context ⊢ parameterType)
    (argPure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
      Safe (Reading.callSubstitution argument boundVar) Measure.Set.univ
  | _, .head => Safe.of_pure argPure Measure.Set.univ
  | _, .tail boundVar => nomatch boundVar

@[trust_claim] theorem gaussian_kernelAt_eq (parameters : Normal.Typed) :
    (Code.kernelAt gaussian Reading.gaussianReading.safe (parameters, ())).map
        (Space.Comparison.toAtomic (.real .all))
        (FirstOrder.Values.toAtomic_measurable (.real .all)) =
      standardNormal.map (fun draw => Carrier.Stock.Real.realLift (Affine.affineAt parameters draw))
        (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
          (Affine.affineAt_measurable parameters)) := by
  have hRead : Reading.gaussianReading.kernel (parameters, ()) =
      (Code.kernelAt gaussian Reading.gaussianReading.safe (parameters, ())).map
        (Space.Comparison.toAtomic (.real .all))
        (FirstOrder.Values.toAtomic_measurable (.real .all)) := by
    rw [FirstOrderInterpretation.kernel_apply, ← FirstOrder.Values.lawMeasure_embed,
      FirstOrder.Values.lawMeasure_eq]
    rfl
  rw [← hRead]
  exact gaussian_affine parameters

private theorem drawReturn_meaning {context : Ctx}
    (safe : Safe (drawReturn (context := context)) Measure.Set.univ)
    (point : base.Refined .all) (jets : ParameterJets.denote base)
    (rest : (environment context).Carrier) :
    Safe.Meaning.meaning (drawReturn (context := context)) safe (point, jets, rest) =
      (drawJet jets point.val,
        (Carrier.Stock.Real.realLift (selection.ofRat 1),
          Carrier.Stock.Real.realLift (selection.ofRat 0))) := by
  let closed := drawReturn (context := [])
  have closedPure : Pure closed := rfl
  have closedSafe : Safe closed Measure.Set.univ := Safe.of_pure closedPure Measure.Set.univ
  let ren : Renaming [.real .all, ParameterJets] (.real .all :: ParameterJets :: context) :=
    fun {_} boundVar => match boundVar with
      | .head => .head
      | .tail .head => .tail .head
  have atClosed : Safe.Meaning.meaning (drawReturn (context := context)) safe (point, jets, rest) =
      Safe.Meaning.meaning closed closedSafe (point, jets, ()) :=
    Safe.Meaning.rename_at closed closedSafe ren safe _ _ fun boundVar => by
      cases boundVar with
      | head => rfl
      | tail restVar =>
          cases restVar with
          | head => rfl
          | tail empty => nomatch empty
  rw [atClosed]
  have rel := Safe.Relation.meaning_related closed closedPure closedSafe
    (point, jets, ()) (point, jets, ())
    ⟨rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, trivial⟩
  have evalEq := drawReturn_eval closedPure point jets ()
  exact (Prod.ext (Prod.ext rel.1.1 rel.1.2) (Prod.ext rel.2.1 rel.2.2)).trans evalEq

private theorem primalParameters_meaning {context : Ctx}
    (safe : Safe (primalParameters (context := context)) Measure.Set.univ)
    (jets : ParameterJets.denote base) (rest : (environment context).Carrier) :
    Safe.Meaning.meaning (primalParameters (context := context)) safe (jets, rest) =
      primalOf jets := by
  let env : (environment (ParameterJets :: context)).Carrier := (jets, rest)
  have v1 : Safe (Phrase.var (.head : Var (ParameterJets :: context) ParameterJets))
      Measure.Set.univ := Safe.var .head
  refine (Safe.Rules.pair_apply _ _ safe
      (Safe.projectFirst (Safe.projectFirst v1))
      (Safe.projectFirst (Safe.projectSecond v1)) env).trans ?_
  rw [Safe.Rules.projectFirst_apply _ _ (Safe.projectFirst v1) env,
    Safe.Rules.projectFirst_apply _ _ v1 env,
    Safe.Rules.projectFirst_apply _ _ (Safe.projectSecond v1) env,
    Safe.Rules.projectSecond_apply _ _ v1 env,
    Safe.Values.var_apply (context := ParameterJets :: context) .head v1 env]
  rfl

/-- Law-level generated program for a Gaussian call at arbitrary QBS `context`. -/
@[trust_claim] def generatedAt {context : Ctx}
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [parameterType] context)
    (argPure : Pure (substitution .head)) :
    GeneratedAt context (ty% ℝ) where
  program :=
    ch% do
      let jets ← pure (dualValue (substitution .head))
      let draw ← gaussian.subst primalSubstitution
      return drawReturn
  safe := Safe.Meaning.bind_safe _ _
    (Safe.ret (Safe.of_pure (dualValue_pure argPure) Measure.Set.univ))
    (Safe.Meaning.bind_safe _ _
      (Safe.subst gaussian primalSubstitution primalSubstitution_safe Reading.gaussianReading.safe)
      (Safe.ret (Safe.of_pure drawReturn_pure Measure.Set.univ)))

/-- Law-level Gaussian reparameterization soundness at arbitrary QBS `context`
(no `FirstOrderContext context` premise). -/
@[trust_claim] theorem gaussian_soundAt {context : Ctx}
    (substitution : RePPL.Ch.Syntax.Binding.Substitution [parameterType] context)
    (argPure : Pure (substitution .head))
    (argSafe : ∀ {ty : Ty} (boundVar : Var [parameterType] ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (loss : LossAt context (ty% ℝ) .two)
    (interchange : AlongRelatedAt (side := .two) context loss.domain fun curve dualInput =>
      AdmissibleAt .two (substitution .head) argPure (curve zero) ∧
        ∃ (family : IntegralFamily standardNormal) (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                loss.value (curve step)
                  (Carrier.Stock.Real.realLift (Affine.affineAt
                    (Safe.Meaning.meaning (substitution .head) (argSafe .head) (curve step))
                    draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := Safe.Meaning.meaning (dualValue (substitution .head))
                  (Safe.of_pure (dualValue_pure argPure) Measure.Set.univ) dualInput
                (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).2)
              slope) :
    SoundAt (Safe.subst gaussian substitution argSafe Reading.gaussianReading.safe)
      (generatedAt substitution argPure) loss := by
  intro curve dualInput related inside
  obtain ⟨admissible, family, slope, integrand, differentiates⟩ :=
    interchange curve dualInput related inside
  have dSafe := Safe.of_pure (dualValue_pure argPure) Measure.Set.univ
  let jets := Safe.Meaning.meaning (dualValue (substitution .head)) dSafe dualInput
  have paramOut := meaning_outcomeRelated (side := .two) (substitution .head) argPure related
    admissible
  obtain ⟨pRaw, pDualRaw, hPRaw, hPDual, paramRel⟩ := paramOut
  have hJetsEq : jets = pDualRaw :=
    Prod.ext (Prod.ext hPDual.1.1 hPDual.1.2) (Prod.ext hPDual.2.1 hPDual.2.2)
  have atZero : Safe.Meaning.meaning (substitution .head) (argSafe .head) (curve zero) =
      primalOf jets := by
    have hP0 : Safe.Meaning.meaning (substitution .head) (argSafe .head) (curve zero) = pRaw zero :=
      Prod.ext (hPRaw zero).1 (hPRaw zero).2
    rw [hP0, hJetsEq]
    exact Prod.ext (Subtype.ext paramRel.1.1) (Subtype.ext paramRel.2.1)
  have pointwise : ∀ draw,
      family.integrand zero draw =
        (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).1 := by
    intro draw
    rw [integrand, atZero]
    have lineRel : OutcomeRelated .two (ty% ℝ)
        (fun step => Carrier.Stock.Real.realLift
          (Euclidean.real.line (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
            (drawJet jets (Affine.affineAt (primalOf jets) draw)).2 step).val)
        (drawJet jets (Affine.affineAt (primalOf jets) draw)) := by
      refine ⟨fun step => Euclidean.real.line
          (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
          (drawJet jets (Affine.affineAt (primalOf jets) draw)).2 step,
        drawJet jets (Affine.affineAt (primalOf jets) draw),
        fun _ => Subtype.ext rfl, ⟨rfl, rfl⟩, ?_⟩
      exact line_related Euclidean.real
        (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
        (drawJet jets (Affine.affineAt (primalOf jets) draw)).2
    have lossRel := loss.related curve dualInput related inside _ _ lineRel
    have lineAt :=
      (line_related (side := .two) Euclidean.real
        (Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
        (drawJet jets (Affine.affineAt (primalOf jets) draw)).2).1
    exact (congrArg (loss.value (curve zero)) (Subtype.ext lineAt)).symm.trans lossRel.1
  refine ⟨family.value, slope, ⟨one, one_positive, fun step _ => ?_⟩, differentiates.2.2, ?_⟩
  · have substEq : Code.kernelAt (gaussian.subst substitution)
        (Safe.subst gaussian substitution argSafe Reading.gaussianReading.safe) (curve step) =
        Code.kernelAt gaussian Reading.gaussianReading.safe
          (Safe.Meaning.meaning (substitution .head) (argSafe .head) (curve step), ()) := by
      change (Laws.embed .prob (space (.real .all))
          (Safe.Meaning.meaning (gaussian.subst substitution) _ (curve step))).val =
        (Laws.embed .prob (space (.real .all))
          (Safe.Meaning.meaning gaussian Reading.gaussianReading.safe _)).val
      congr 2
      refine Safe.Meaning.subst_at gaussian Reading.gaussianReading.safe substitution argSafe _ _ _ ?_
      intro _ boundVar
      cases boundVar with
      | head => rfl
      | tail rest => nomatch rest
    change HasRealIntegral (Code.kernelAt (gaussian.subst substitution)
        (Safe.subst gaussian substitution argSafe Reading.gaussianReading.safe) (curve step))
      (loss.value (curve step)) (family.value step)
    rw [substEq]
    have hMap := gaussian_kernelAt_eq
      (Safe.Meaning.meaning (substitution .head) (argSafe .head) (curve step))
    have hInt : HasRealIntegral
        (standardNormal.map
          (fun draw => Carrier.Stock.Real.realLift
            (Affine.affineAt
              (Safe.Meaning.meaning (substitution .head) (argSafe .head) (curve step)) draw))
          (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
            (Affine.affineAt_measurable _)))
        (loss.value (curve step)) (family.value step) :=
      Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
        (MeasurableMap.comp (loss.value_measurable (curve step))
          (FirstOrder.Values.ofAtomic_measurable (.real .all)))
        ((family.certified step).congr (integrand step))
    rw [← hMap] at hInt
    exact (Probability.Inference.Derivative.Continuous.hasRealIntegral_map_iff _ _ _
      (MeasurableMap.comp (loss.value_measurable (curve step))
        (FirstOrder.Values.ofAtomic_measurable (.real .all)))).mp hInt
  · have drSafe := Safe.of_pure (drawReturn_pure (context := Dual.Core.dualCtx context))
      Measure.Set.univ
    have pSubSafe := Safe.subst gaussian
      (primalSubstitution (context := Dual.Core.dualCtx context))
      primalSubstitution_safe Reading.gaussianReading.safe
    let drawMap : MeasurableMap (space (.real .all)).toMeasurable
        (space (Code.entryTy (ty% ℝ))).toMeasurable
        (fun draw => (drawJet jets draw.val,
          (Carrier.Stock.Real.realLift (selection.ofRat 1),
            Carrier.Stock.Real.realLift (selection.ofRat 0)))) :=
      (funext fun draw => drawReturn_meaning drSafe draw jets dualInput) ▸
        (Hom.comp (Safe.Meaning.meaning drawReturn drSafe)
          (QuasiBorel.Space.pair (Hom.identity _)
            (Hom.constant _ _ (jets, dualInput)))).toMeasurable
    have gKernel : (generatedAt substitution argPure).kernel dualInput =
        (Code.kernelAt gaussian Reading.gaussianReading.safe (primalOf jets, ())).map
          (fun draw => (drawJet jets draw.val,
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0)))) drawMap := by
      have innerSafe : Safe (.bind (gaussian.subst primalSubstitution) (.ret drawReturn))
          Measure.Set.univ :=
        Safe.Meaning.bind_safe _ _ pSubSafe (Safe.ret drSafe)
      unfold generatedAt GeneratedAt.kernel
      erw [Code.kernelAt_ret_bind (dualValue (substitution .head)) _ _ dSafe innerSafe dualInput]
      have hBind := Code.kernelAt_bind_ret (gaussian.subst primalSubstitution) drawReturn innerSafe
        pSubSafe drSafe (jets, dualInput)
        (fun draw => (drawJet jets draw.val,
          (Carrier.Stock.Real.realLift (selection.ofRat 1),
            Carrier.Stock.Real.realLift (selection.ofRat 0))))
        (fun draw => drawReturn_meaning drSafe draw jets dualInput) drawMap
      rw [hBind]
      have substPrimal : Code.kernelAt (gaussian.subst primalSubstitution) pSubSafe
            (jets, dualInput) =
          Code.kernelAt gaussian Reading.gaussianReading.safe (primalOf jets, ()) := by
        change (Laws.embed .prob (space (.real .all))
            (Safe.Meaning.meaning (gaussian.subst primalSubstitution) pSubSafe (jets, dualInput))).val =
          (Laws.embed .prob (space (.real .all))
            (Safe.Meaning.meaning gaussian Reading.gaussianReading.safe (primalOf jets, ()))).val
        congr 2
        refine Safe.Meaning.subst_at gaussian Reading.gaussianReading.safe primalSubstitution
          primalSubstitution_safe pSubSafe (jets, dualInput) (primalOf jets, ()) ?_
        intro _ boundVar
        cases boundVar with
        | head => exact primalParameters_meaning _ jets dualInput
        | tail rest => nomatch rest
      rw [substPrimal]
    rw [gKernel]
    erw [Probability.Inference.Derivative.Continuous.Estimates.map_iff _ _ _
        (loss.primalReadout_measurable dualInput) (loss.tangentReadout_measurable dualInput)]
    have hMap := gaussian_kernelAt_eq (primalOf jets)
    have pMeas : MeasurableMap (FirstOrder.real .all).space borel
        (fun draw : base.Refined .all => loss.primalReadout dualInput
          (drawJet jets draw.val,
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0)))) :=
      MeasurableMap.comp (loss.primalReadout_measurable dualInput)
        (MeasurableMap.comp drawMap (FirstOrder.Values.ofAtomic_measurable (.real .all)))
    have tMeas : MeasurableMap (FirstOrder.real .all).space borel
        (fun draw : base.Refined .all => loss.tangentReadout dualInput
          (drawJet jets draw.val,
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0)))) :=
      MeasurableMap.comp (loss.tangentReadout_measurable dualInput)
        (MeasurableMap.comp drawMap (FirstOrder.Values.ofAtomic_measurable (.real .all)))
    have hEstStd : Probability.Inference.Derivative.Continuous.Estimates
        (standardNormal.map
          (fun draw => Carrier.Stock.Real.realLift (Affine.affineAt (primalOf jets) draw))
          (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
            (Affine.affineAt_measurable (primalOf jets))))
        (fun draw => loss.primalReadout dualInput
          (drawJet jets draw.val,
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0))))
        (fun draw => loss.tangentReadout dualInput
          (drawJet jets draw.val,
            (Carrier.Stock.Real.realLift (selection.ofRat 1),
              Carrier.Stock.Real.realLift (selection.ofRat 0))))
        (family.value zero) slope := by
      erw [Probability.Inference.Derivative.Continuous.Estimates.map_iff _ _ _ pMeas tMeas]
      refine ⟨(family.certified zero).congr fun draw => ?_, differentiates.2.1.congr fun draw => ?_⟩
      · simp only [LossDataAt.primalReadout, Carrier.Stock.Real.realLift, ofRat_one, mul_one]
        exact pointwise draw
      · simp only [LossDataAt.tangentReadout, Carrier.Stock.Real.realLift, ofRat_one, ofRat_zero,
          mul_one, mul_zero, add_zero]
        rfl
    rw [← hMap] at hEstStd
    exact (Probability.Inference.Derivative.Continuous.Estimates.map_iff _ _ _ pMeas tMeas).mp
      hEstStd

/-- Law-level Gaussian call summary at arbitrary QBS `context` for any loss
reading the identity outcome and jet. -/
@[trust_claim] noncomputable def gaussianCallPositiveAt {context : Ctx}
    (argument : context ⊢ parameterType) (loss : LossAt context (ty% ℝ) .two)
    (argPure : Pure argument)
    (admissible : AlongRelatedAt (side := .two) context loss.domain fun curve _ =>
      AdmissibleAt .two argument argPure (curve zero))
    (hVal : ∀ input outcome, loss.value input outcome = outcome.val)
    (hDual : ∀ dualInput dualOutcome,
      loss.dual dualInput dualOutcome = (dualOutcome.1.val, dualOutcome.2.val)) :
    BuiltAt (ch% gaussian argument : Code context .prob (.real .all)) loss where
  safe := Safe.subst gaussian (Reading.callSubstitution argument)
    (callSubstitution_safe argument argPure) Reading.gaussianReading.safe
  generated := generatedAt (Reading.callSubstitution argument) argPure
  sound := gaussian_soundAt (Reading.callSubstitution argument) argPure
    (callSubstitution_safe argument argPure) loss fun curve dualInput related inside => by
      have aSafe := Safe.of_pure argPure Measure.Set.univ
      have dSafe := Safe.of_pure (dualValue_pure argPure) Measure.Set.univ
      let jets := Safe.Meaning.meaning (dualValue argument) dSafe dualInput
      have argOut := meaning_outcomeRelated (side := .two) argument argPure related
        (admissible curve dualInput related inside)
      obtain ⟨aRaw, aDualRaw, hARaw, hADual, argRel⟩ := argOut
      have hJetsEq : jets = aDualRaw :=
        Prod.ext (Prod.ext hADual.1.1 hADual.1.2) (Prod.ext hADual.2.1 hADual.2.2)
      have meanDeriv : HasDerivative
          (fun step => (Safe.Meaning.meaning argument aSafe (curve step)).1.val) zero jets.1.2.val := by
        have eq1 : (fun step => (Safe.Meaning.meaning argument aSafe (curve step)).1.val) =
            fun step => (aRaw step).1.val :=
          funext fun step => congrArg Subtype.val (hARaw step).1
        rw [eq1, hJetsEq]
        exact argRel.1.2
      have varDeriv : HasDerivative
          (fun step => (Safe.Meaning.meaning argument aSafe (curve step)).2.val) zero jets.2.2.val := by
        have eq1 : (fun step => (Safe.Meaning.meaning argument aSafe (curve step)).2.val) =
            fun step => (aRaw step).2.val :=
          funext fun step => congrArg Subtype.val (hARaw step).2
        rw [eq1, hJetsEq]
        exact argRel.2.2
      have startVar : (Safe.Meaning.meaning argument aSafe (curve zero)).2.val = jets.2.1.val := by
        rw [congrArg Subtype.val (hARaw zero).2, hJetsEq]
        exact argRel.2.1
      let family : IntegralFamily standardNormal :=
        { integrand := fun step draw =>
            Affine.affineAt (Safe.Meaning.meaning argument aSafe (curve step)) draw
          value := fun step => (Safe.Meaning.meaning argument aSafe (curve step)).1.val
          certified := fun _ => affine_mean _ _ }
      refine ⟨admissible curve dualInput related inside, family, jets.1.2.val,
        fun step draw => (hVal (curve step)
          (Carrier.Stock.Real.realLift
            (Affine.affineAt (Safe.Meaning.meaning argument aSafe (curve step)) draw))).symm,
        fun draw => ?_, ?_, meanDeriv⟩
      · change HasDerivative
            (fun step => Affine.affineAt (Safe.Meaning.meaning argument aSafe (curve step)) draw)
            zero (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).2
        rw [hDual]
        have root := hasDerivative_comp
          (Probability.Analysis.sqrt_hasDerivative
            (Safe.Meaning.meaning argument aSafe (curve zero)).2.val
            (Safe.Meaning.meaning argument aSafe (curve zero)).2.property)
          varDeriv
        have root' : HasDerivative
            (fun step =>
              (Probability.Analysis.sqrt
                (NNReal.ofReal (Safe.Meaning.meaning argument aSafe (curve step)).2.val)).val)
            zero
            (mul
              (inverse (mul (selection.ofRat 2)
                (Probability.Analysis.sqrt (NNReal.ofReal jets.2.1.val)).val))
              jets.2.2.val) := by
          rw [← startVar]
          simpa only [one_add_one] using root
        have scaled := hasDerivative_mul root' (hasDerivative_const draw zero)
        rw [mul_zero, add_zero] at scaled
        have moving := hasDerivative_add meanDeriv scaled
        show HasDerivative
          (fun step => Affine.affineAt (Safe.Meaning.meaning argument aSafe (curve step)) draw) zero
          (drawJet jets (Affine.affineAt (primalOf jets) draw)).2.val
        rw [drawJet_affine_tangent]
        exact moving
      · exact (affine_mean jets.1.2.val _).congr fun draw => by
          change add jets.1.2.val (mul _ draw) =
            (loss.dual dualInput (drawJet jets (Affine.affineAt (primalOf jets) draw))).2
          rw [hDual]
          exact (drawJet_affine_tangent jets draw).symm

run_meta
  Plan.At.registerLawSummary ``RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian
    ``gaussianCallPositiveAt

end Law

end RePPL.Inference.ADEV.Distributions.Normal

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
