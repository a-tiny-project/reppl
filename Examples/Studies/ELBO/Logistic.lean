module
public import RePPL.Inference.ADEV.Sound
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.ELBO.Models

public import RePPL.Inference.Derive
import RePPL.Inference.Derive.ADEV
public import RePPL.Inference.ADEV.Expose
public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes
public import RePPL.Distributions.BernoulliLogit
public import RePPL.Ch.Carrier.Reduce
public import RePPL.Ch.Surface.Notation
public import Probability.Analysis.Gaussian.Curve
meta import Trust.Claim
meta import RePPL.Ch.Surface.Notation
import RePPL.Meta.ShareProofs

@[expose] public section

/-! # The ELBO of a Bayesian logistic regression

The model puts a standard Normal prior on the weights `w ∈ ℝ^D`. Each of `N`
labelled points `(x_i, y_i)`, with `y_i = ±1`, has likelihood `σ(y_i x_i · w)`,
where `σ(t) = 1 / (1 + exp (−t))`. The guide is mean-field: the diagonal Normal
at `θ = (μ, ρ)`, whose lane `d` has mean `μ_d` and scale `exp ρ_d`. The ELBO at
`θ` is the guide's mean of `log N(w; 0, I) + Σ_i log σ(y_i x_i · w) − log q_θ(w)`.

`elbo` draws `w` from the guide and returns
`Σ_d (ρ_d + 1/2 − w_d²/2) − Σ_i softplus (−y_i x_i · w)`, with the guide's
entropy in closed form. A lane's log guide is `−ε_d²/2 − ρ_d − (log 2π)/2` at
the reparameterized draw `w = μ + exp ρ ⊙ ε`, and its log prior is
`−w_d²/2 − (log 2π)/2`. So the normalizers cancel, and the lane keeps
`ρ_d + 1/2 − w_d²/2` and a correction `ε_d²/2 − 1/2` of standard mean zero
(`lane_logRatio`). A point's log-likelihood is the negated softplus of its
negated margin (`BernoulliLogit.logLikelihood_eq`).

`elbo_value` states that the program's mean is the ELBO, written with
Probability's Gaussian log densities. `elbo_law` reads the program's law as the
standard vector pushed through the objective at the reparameterized draw.

The data enter as tensor literals, through the `ch def`s' `host` binders. `X`
is an `N × D` matrix of rationals and `y` a vector of `N` labels, fixed when the
program is built, so the sums over points and features are reductions of
tabulated tensors. Every theorem holds
for every `D`, `N`, `X` and `y`.

`derive` answers the ELBO's directional request at every `D`, `N` and data, as
the closing example shows. The fold cuts the draw at the diagonal Normal's
summary and leaves two premises, and one quadratic envelope of the objective's
reparameterized reading closes both (`elbo_envelope`). The lanes' terms are
enveloped through their log scales and squares, and each point's softplus
through its margin's lanes, since softplus is 1-Lipschitz and within
`log 2 + |a|` of zero.
-/

set_option autoImplicit false

namespace Examples.Studies.ELBO.Logistic

open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis (exp exp_positive exp_add log_exp pi pi_positive)
open Probability.Analysis.Logarithm (log_mul logIntegral)
open Probability.Analysis.Gaussian (logDensity)
open Examples.Studies.ELBO.Models.Logistic
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Inference.ADEV.Requests.Directional RePPL.Inference.ADEV.Sound RePPL.Inference.ADEV.Code RePPL.Inference.ADEV.Dual.Core RePPL.Inference.ADEV.Dual.Admissibility RePPL.Inference.ADEV.Rules
open RePPL.Distributions RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope RePPL.Distributions.DiagonalNormal.Law RePPL.Distributions.DiagonalNormal.Code RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes

variable {D N : Nat}

/-! ### The program -/

/-- The program binds the call into the returned objective. -/
theorem elbo_eq (D N : Nat) (X : Fin N → Fin D → Rat) (y : Fin N → Rat) :
    elbo X y =
      .bind ((diagonalNormal (D := D)).subst (callSubstitution (.var .head)))
        (.ret (objective X y)) :=
  rfl

theorem objective_pure (D N : Nat) (X : Fin N → Fin D → Rat) (y : Fin N → Rat) :
    Pure (objective X y) :=
  rfl

/-! ### The objective's reading -/

/-- One half. -/
noncomputable def oneHalf : selection.Carrier := selection.ofRat (1 / 2)

/-- Point `i`'s label. -/
noncomputable def label (y : Fin N → Rat) (i : Shape.Index [N]) : selection.Carrier :=
  selection.ofRat (y i.1)

/-- Point `i`'s linear predictor at the weights: `x_i · w`. -/
noncomputable def predictor (X : Fin N → Fin D → Rat) (i : Shape.Index [N]) (w : Draw D) :
    selection.Carrier :=
  additiveLaws.listSum
    ((Shape.enumerate [D]).map fun d => mul (selection.ofRat (X i.1 d.1)) (w d).val)

/-- A lane's term at log scale `ρ` and draw `w`: `ρ + 1/2 − w²/2`. -/
noncomputable def laneTerm (scale draw : selection.Carrier) : selection.Carrier :=
  sub (add scale oneHalf) (mul (mul draw draw) oneHalf)

/-- The objective, read in the order every reduction reads its keys. -/
noncomputable def objectiveReading (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D)
    (w : Draw D) : selection.Carrier :=
  sub (additiveLaws.listSum ((Shape.enumerate [D]).map fun d => laneTerm (θ.2 d).val (w d).val))
    (additiveLaws.listSum ((Shape.enumerate [N]).map fun i =>
      BernoulliLogit.softplus (neg (mul (label y i) (predictor X i w)))))

/-- Lifting beneath a binder keeps its new variable. -/
private theorem lift_head {source target : Ctx} {bound : Ty} (images : Substitution source target) :
    Substitution.lift (bound := bound) images .head = .var .head :=
  rfl

/-- A single substitution puts its replacement at the new variable. -/
private theorem single_head {context : Ctx} {bound : Ty} (replacement : Val context bound) :
    Substitution.single replacement .head = replacement :=
  rfl

/-- The objective reads its reading. -/
theorem objective_eval (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (point : Draw D)
    (input : Env base [parameterType D]) :
    ((objective X y).eval base (objective_pure D N X y) (point, input)).val =
      objectiveReading X y input.1 point := by
  simp only [objective, softplus, Phrase.call, Assignment.substitution, Assignment.get_cons_head,
    Phrase.subst, phrase_eval, Var.get]
  change sub (base.reduceAt .sum .all rfl fun (d : Shape.Index [D]) =>
        Carrier.Stock.Real.realLift (laneTerm (input.1.2 d).val (point d).val)).val
      (base.reduceAt .sum .all rfl fun (i : Shape.Index [N]) =>
        Carrier.Stock.Real.realLift (logIntegral (add (selection.ofRat 1) (exp (neg (mul (label y i)
          (base.reduceAt .sum .all rfl fun (d : Shape.Index [D]) =>
            Carrier.Stock.Real.realLift (mul (selection.ofRat (X i.1 d.1)) (point d).val)).val)))))).val = _
  simp only [reduceAt_sum_eq_listSum, ofRat_one]
  rfl

/-! ### The envelope -/

/-- The objective's reading at the reparameterized draw has a quadratic
envelope. A lane's term is its log scale and a constant less half its square.
A point's softplus keeps the envelope of its negated margin, a combination of
the lanes, since softplus is 1-Lipschitz and within `log 2 + |a|` of zero. -/
theorem objectiveReading_envelope (X : Fin N → Fin D → Rat) (y : Fin N → Rat)
    (domain : Env base [parameterType D] → Prop) :
    ∃ size slope,
      QuadraticEnvelope [parameterType D] domain
        (fun input noise => objectiveReading X y input.1 (affineVector input.1 noise)) size slope :=
  ⟨_, _,
    (QuadraticEnvelope.minus
        (QuadraticEnvelope.listSum
          (fun index : Shape.Index [D] =>
            ((QuadraticEnvelope.logScale (parameterReading D domain) index).plus
                (QuadraticEnvelope.constant oneHalf)).minus
              ((QuadraticEnvelope.laneSquare (parameterReading D domain) index).scaleRight oneHalf))
          (Shape.enumerate [D]))
        (QuadraticEnvelope.listSum
          (fun i : Shape.Index [N] =>
            ((((QuadraticEnvelope.listSum
                  (fun index : Shape.Index [D] =>
                    (QuadraticEnvelope.lane (parameterReading D domain) index).scale
                      (selection.ofRat (X i.1 index.1)))
                  (Shape.enumerate [D])).scale
                (label y i)).negate).lipschitz
              BernoulliLogit.softplus (BernoulliLogit.softplus_size zero).1
              BernoulliLogit.softplus_abs_le BernoulliLogit.softplus_lipschitz))
          (Shape.enumerate [N]))).congr
      fun _ _ => rfl⟩

/-- The objective's reparameterized reading, read through the returned value,
has a quadratic envelope. -/
theorem elbo_envelope (X : Fin N → Fin D → Rat) (y : Fin N → Rat)
    (domain : Env base [parameterType D] → Prop) :
    ∃ size slope,
      QuadraticEnvelope [parameterType D] domain
        (fun input noise =>
          ((objective X y).eval base (objective_pure D N X y)
            (affineVector
                ((Phrase.var .head : [parameterType D] ⊢ parameterType D).eval base rfl input)
                noise,
              input)).val)
        size slope := by
  obtain ⟨size, slope, envelope⟩ := objectiveReading_envelope X y domain
  exact ⟨size, slope, envelope.congr fun input _ => by
    simp only [phrase_eval, Var.get]
    exact objective_eval X y _ input⟩

/-! ### The program's law and mean -/

/-- The objective at the reparameterized draw is measurable in the noise. -/
theorem objective_measurable (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D) :
    MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all) (realSpace .all)
      (fun noise =>
        (objective X y).eval base (objective_pure D N X y) (affineVector θ noise, (θ, ()))) :=
  MeasurableMap.comp
    (Evidence.valueMeasurable
      (FirstOrderContext.cons (.tensor [D] (.real .all)) (parameterEnvironment D)) (.real .all)
      (objective X y) (objective_pure D N X y))
    (Space.pair_measurable (affineVector_measurable θ)
      (MeasurableMap.constant _ (parameterEnvironment D).space (θ, ())))

/-- The objective's reading of the reparameterized draw is measurable in the
noise. -/
theorem objectiveReading_measurable (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D) :
    MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all) borel
      (fun noise => objectiveReading X y θ (affineVector θ noise)) := by
  have same : (fun noise =>
        ((objective X y).eval base (objective_pure D N X y) (affineVector θ noise, (θ, ()))).val) =
      fun noise => objectiveReading X y θ (affineVector θ noise) := funext fun noise =>
    objective_eval X y _ (θ, ())
  exact @Eq.mp _ _
    (congrArg (MeasurableMap (Space.pi fun _ : Shape.Index [D] => realSpace .all) borel) same)
    (MeasurableMap.comp (real_inclusion_measurable .all) (objective_measurable X y θ))

/-- Under every reading the program's law at `θ` is the standard vector pushed
through the objective at the reparameterized draw. -/
@[trust_claim] theorem elbo_law (X : Fin N → Fin D → Rat) (y : Fin N → Rat)
    (reading : FirstOrderInterpretation (parameterEnvironment D) (.real .all) (elbo X y))
    (θ : Parameter D) :
    reading.kernel (θ, ()) =
      (standardVector D).map
        (fun noise => Carrier.Stock.Real.realLift (objectiveReading X y θ (affineVector θ noise)))
        (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
          (objectiveReading_measurable X y θ)) := by
  have read : RePPL.Ch.Syntax.Binding.Substitution.eval base
        (callSubstitution (D := D) (context := [ty% ℝ^[D] × ℝ^[D]]) (.var .head))
        (callSubstitution_pure rfl) (θ, ()) = (θ, ()) := by
    refine Prod.ext ?_ rfl
    show (Phrase.var .head : [ℝ^[D] × ℝ^[D]] ⊢ ℝ^[D] × ℝ^[D]).eval base rfl (θ, ()) = θ
    simp only [phrase_eval, Var.get]
  revert reading
  rw [elbo_eq]
  intro reading
  rw [bind_return_apply (.tensor [D] (.real .all)) (objective X y) (objective_pure D N X y) reading
      (θ, ()),
    FirstOrderInterpretation.kernel_subst_apply (Δ := [ty% ℝ^[D] × ℝ^[D]])
      (reading.source (a := .tensor [D] (.real .all))) (diagonalNormalReading D)
      (callSubstitution_pure rfl)
      (fun boundVar => Meaning.Safe.of_pure (callSubstitution_pure rfl boundVar) _) (θ, ()),
    read, diagonalNormal_affine (diagonalNormalReading D) θ, Measure.map_comp]
  exact Measure.map_congr_function _ _ _
    (funext fun noise => Subtype.ext (objective_eval X y _ (θ, ())))

/-! ### The program's mean is the ELBO -/

/-- A sum over listed keys distributes over a pointwise sum. -/
private theorem listSum_add {ι : Type} (left right : ι → selection.Carrier) :
    (keys : List ι) →
      additiveLaws.listSum (keys.map fun key => add (left key) (right key)) =
        add (additiveLaws.listSum (keys.map left)) (additiveLaws.listSum (keys.map right))
  | [] => by
      show zero = add zero zero
      real_grind
  | key :: keys => by
      have rest := listSum_add left right keys
      show add (add (left key) (right key))
          (additiveLaws.listSum (keys.map fun key => add (left key) (right key))) =
        add (add (left key) (additiveLaws.listSum (keys.map left)))
          (add (right key) (additiveLaws.listSum (keys.map right)))
      rw [rest]
      real_grind

/-- A sum over listed keys distributes over a pointwise difference. -/
private theorem listSum_sub {ι : Type} (left right : ι → selection.Carrier) :
    (keys : List ι) →
      additiveLaws.listSum (keys.map fun key => sub (left key) (right key)) =
        sub (additiveLaws.listSum (keys.map left)) (additiveLaws.listSum (keys.map right))
  | [] => by
      show zero = sub zero zero
      real_grind
  | key :: keys => by
      have rest := listSum_sub left right keys
      show add (sub (left key) (right key))
          (additiveLaws.listSum (keys.map fun key => sub (left key) (right key))) =
        sub (add (left key) (additiveLaws.listSum (keys.map left)))
          (add (right key) (additiveLaws.listSum (keys.map right)))
      rw [rest]
      real_grind

/-- A sum over listed keys commutes with negation. -/
private theorem listSum_neg {ι : Type} (values : ι → selection.Carrier) :
    (keys : List ι) →
      additiveLaws.listSum (keys.map fun key => neg (values key)) =
        neg (additiveLaws.listSum (keys.map values))
  | [] => by
      show zero = neg zero
      real_grind
  | key :: keys => by
      have rest := listSum_neg values keys
      show add (neg (values key)) (additiveLaws.listSum (keys.map fun key => neg (values key))) =
        neg (add (values key) (additiveLaws.listSum (keys.map values)))
      rw [rest]
      real_grind

/-- A lane's correction at the noise `ε`: `ε²/2 − 1/2`. -/
noncomputable def centered (noise : selection.Carrier) : selection.Carrier :=
  sub (mul (mul noise noise) oneHalf) oneHalf

/-- The lanes' corrections, `Σ_d (ε_d²/2 − 1/2)`. -/
noncomputable def correction (noise : Draw D) : selection.Carrier :=
  additiveLaws.listSum ((Shape.enumerate [D]).map fun d => centered (noise d).val)

/-- The corrections over listed keys are half the squares less half the count. -/
private theorem centered_listSum {ι : Type} (values : ι → selection.Carrier) :
    (keys : List ι) →
      additiveLaws.listSum (keys.map fun key => centered (values key)) =
        sub (mul oneHalf (additiveLaws.listSum (keys.map fun key => mul (values key) (values key))))
          (mul oneHalf (additiveLaws.listSum (keys.map fun _ => one)))
  | [] => by
      show zero = sub (mul oneHalf zero) (mul oneHalf zero)
      real_grind
  | key :: keys => by
      have rest := centered_listSum values keys
      show add (centered (values key))
          (additiveLaws.listSum (keys.map fun key => centered (values key))) =
        sub
          (mul oneHalf
            (add (mul (values key) (values key))
              (additiveLaws.listSum (keys.map fun key => mul (values key) (values key)))))
          (mul oneHalf (add one (additiveLaws.listSum (keys.map fun _ => one))))
      rw [rest]
      unfold centered
      real_grind

/-- The corrections have standard mean zero, since each `ε_d²` has mean one. -/
theorem standardVector_correction (D : Nat) :
    HasRealIntegral (standardVector D) correction zero := by
  have shifted := ((standardVector_squareSum D).smul oneHalf).sub (HasRealIntegral.const
    (standardVector_isProbability D)
    (mul oneHalf (additiveLaws.listSum ((Shape.enumerate [D]).map fun _ => one))))
  rw [sub_self] at shifted
  exact shifted.congr fun noise =>
    (centered_listSum (fun d => (noise d).val) (Shape.enumerate [D])).symm

/-- At the reparameterized draw `w = μ + exp ρ · ε`, a lane's log prior less its
log guide is the lane's term of the objective plus `ε²/2 − 1/2`. The
normalizers' `log 2π` cancel, the guide's normalizer leaves `ρ`, and the
guide's quadratic is `ε²/2`. -/
@[trust_claim] theorem lane_logRatio (mean scale noise : selection.Carrier) :
    sub (logDensity zero one (laneAffine mean scale noise))
        (logDensity mean (variance scale) (laneAffine mean scale noise)) =
      add (laneTerm scale (laneAffine mean scale noise)) (centered noise) := by
  have positive := exp_positive scale
  have cancel := mul_inverse_cancel_of_positive positive
  have circle : lt zero (mul (selection.ofRat 2) pi) := mul_positive ofRat_two_positive pi_positive
  have offset : sub (laneAffine mean scale noise) mean = mul (exp scale) noise := by
    unfold laneAffine
    real_grind
  have square : variance scale = mul (exp scale) (exp scale) := by
    rw [variance, ← exp_add]
    congr 1
    real_grind
  have guideLog : logIntegral (mul (mul (selection.ofRat 2) pi) (variance scale)) =
      add (logIntegral (mul (selection.ofRat 2) pi)) (mul (selection.ofRat 2) scale) := by
    rw [log_mul _ _ circle (variance_positive scale), variance, log_exp]
  have halfValue : oneHalf = div one (selection.ofRat 2) := by rw [oneHalf, ofRat_div, ofRat_one]
  unfold logDensity laneTerm centered
  rw [offset, guideLog, square, halfValue]
  simp only [mul_one, div_eq_mul_inverse, inverse_mul_total]
  real_grind

/-- The intended ELBO's integrand at `θ = (μ, ρ)` and the weights `w`: the log
prior `Σ_d log N(w_d; 0, 1)`, plus the log-likelihood `Σ_i log σ(y_i x_i · w)`,
less the log guide `Σ_d log N(w_d; μ_d, exp (2ρ_d))`. -/
noncomputable def intended (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D)
    (w : Draw D) : selection.Carrier :=
  sub
    (add (additiveLaws.listSum ((Shape.enumerate [D]).map fun d => logDensity zero one (w d).val))
      (additiveLaws.listSum ((Shape.enumerate [N]).map fun i =>
        BernoulliLogit.logLikelihood (label y i) (predictor X i w))))
    (additiveLaws.listSum
      ((Shape.enumerate [D]).map fun d => logDensity (θ.1 d).val (variance (θ.2 d).val) (w d).val))

/-- At the reparameterized draw the intended integrand is the objective plus the
lanes' corrections. -/
theorem intended_affine (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D)
    (noise : Draw D) :
    intended X y θ (affineVector θ noise) =
      add (objectiveReading X y θ (affineVector θ noise)) (correction noise) := by
  have each : ∀ d,
      sub (logDensity zero one (affineVector θ noise d).val)
          (logDensity (θ.1 d).val (variance (θ.2 d).val) (affineVector θ noise d).val) =
        add (laneTerm (θ.2 d).val (affineVector θ noise d).val) (centered (noise d).val) := fun d =>
          lane_logRatio (θ.1 d).val (θ.2 d).val (noise d).val
  have lanes : sub
        (additiveLaws.listSum
          ((Shape.enumerate [D]).map fun d => logDensity zero one (affineVector θ noise d).val))
        (additiveLaws.listSum ((Shape.enumerate [D]).map fun d =>
          logDensity (θ.1 d).val (variance (θ.2 d).val) (affineVector θ noise d).val)) =
      add
        (additiveLaws.listSum
          ((Shape.enumerate [D]).map fun d => laneTerm (θ.2 d).val (affineVector θ noise d).val))
        (correction noise) := by
    rw [← listSum_sub]
    simp only [each]
    exact listSum_add _ _ _
  have points : additiveLaws.listSum ((Shape.enumerate [N]).map fun i =>
        BernoulliLogit.logLikelihood (label y i) (predictor X i (affineVector θ noise))) =
      neg (additiveLaws.listSum ((Shape.enumerate [N]).map fun i =>
        BernoulliLogit.softplus
          (neg (mul (label y i) (predictor X i (affineVector θ noise)))))) := by
    simp only [BernoulliLogit.logLikelihood_eq]
    exact listSum_neg _ _
  unfold intended objectiveReading
  rw [points]
  real_grind

/-- The objective at the reparameterized draw has a certified standard mean,
since its envelope dominates it. -/
theorem objective_integrable (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D) :
    ∃ value,
      HasRealIntegral (standardVector D)
        (fun noise => objectiveReading X y θ (affineVector θ noise)) value := by
  obtain ⟨_, _, envelope⟩ :=
    objectiveReading_envelope X y (fun _ : Env base [parameterType D] => True)
  exact envelope.integrable (context := [ty% ℝ^[D] × ℝ^[D]]) (input := (θ, ()))
    (objectiveReading_measurable X y θ)

/-- The ELBO at `θ`: the objective's standard mean at the reparameterized
draw. -/
noncomputable def elboMean (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D) :
    selection.Carrier :=
  Classical.choose (objective_integrable X y θ)

theorem elboMean_spec (X : Fin N → Fin D → Rat) (y : Fin N → Rat) (θ : Parameter D) :
    HasRealIntegral (standardVector D) (fun noise => objectiveReading X y θ (affineVector θ noise))
      (elboMean X y θ) :=
  Classical.choose_spec (objective_integrable X y θ)

/-- Under every reading the program's mean at `θ` is `elboMean`. -/
@[trust_claim] theorem elbo_mean (X : Fin N → Fin D → Rat) (y : Fin N → Rat)
    (reading : FirstOrderInterpretation (parameterEnvironment D) (.real .all) (elbo X y))
    (θ : Parameter D) :
    HasRealIntegral (reading.kernel (θ, ())) (fun sample => sample.val) (elboMean X y θ) := by
  rw [elbo_law X y reading θ]
  exact Probability.Inference.Derivative.Continuous.hasRealIntegral_map _ _ _
    (real_inclusion_measurable .all) (elboMean_spec X y θ)

/-- The program's mean at `θ` is the ELBO there: the program's samples and the
intended integrand at the reparameterized draw have one certified mean. -/
@[trust_claim] theorem elbo_value (X : Fin N → Fin D → Rat) (y : Fin N → Rat)
    (reading : FirstOrderInterpretation (parameterEnvironment D) (.real .all) (elbo X y))
    (θ : Parameter D) :
    ∃ value,
      HasRealIntegral (reading.kernel (θ, ())) (fun sample => sample.val) value ∧
        HasRealIntegral (standardVector D) (fun noise => intended X y θ (affineVector θ noise))
          value := by
  refine ⟨elboMean X y θ, elbo_mean X y reading θ, ?_⟩
  have corrected := (elboMean_spec X y θ).add (standardVector_correction D)
  rw [add_zero] at corrected
  exact corrected.congr fun noise => (intended_affine X y θ noise).symm

/-- The program read through the call and the return. -/
theorem elboReading (X : Fin N → Fin D → Rat) (y : Fin N → Rat) :
    FirstOrderInterpretation (parameterEnvironment D) (.real .all) (elbo X y) :=
  FirstOrderInterpretation.bind
    ((diagonalNormalReading D).subst (parameterEnvironment D) (callSubstitution (.var .head))
      fun boundVar => Meaning.Safe.of_pure (callSubstitution_pure rfl boundVar) _)
    (FirstOrderInterpretation.ret (o := .real .all) (value := objective X y)
      (objective_pure D N X y))

/-! ### The derivative by `derive` -/

/-- The objective is admissible at every draw. -/
theorem objective_admissible (X : Fin N → Fin D → Rat) (y : Fin N → Rat)
    (environment : Env base [ty% ℝ^[D], parameterType D]) :
    Admissible .two (objective X y) (objective_pure D N X y) environment := by
  repeat' (first | exact True.intro | intro _ | refine ⟨?_, ?_⟩)

/-- Every parameter is valid. -/
def everywhere (D : Nat) : (parameterType D).denote base → Prop := fun _ => True

/-- `derive` answers the ELBO's directional request, its derivative along every
direction at every parameter. The fold cuts the draw at the diagonal Normal's
summary, and `elbo_envelope` closes both premises it leaves: the interchange
through `ret_interchange`, and the bind's integrability through
`BindIntegrable.ofDiagonalNormalReturn`. The bind's premise reads each node's
generated program through its record, so `expose_generated` reads the records
by the kernel's reduction first. -/
noncomputable def gradient (D N : Nat) (X : Fin N → Fin D → Rat) (y : Fin N → Rat) :
    DirectionalAnswer (.product (.tensor [D] .real) (.tensor [D] .real)) (everywhere D)
      (elbo X y) := by
  share_proofs
    derive
    · exact (elbo_envelope X y (validDomain (everywhere D))).elim fun _ bounds =>
        bounds.elim fun _ envelope =>
          ret_interchange (environment := parameterEnvironment D) (.var .head) rfl rfl _
            (objective_pure D N X y) _ _ (fun _ _ _ _ => True.intro) envelope
    · intro _ _ related inside
      expose_generated
      refine (elbo_envelope X y (validDomain (everywhere D))).elim fun _ bounds =>
        bounds.elim fun _ envelope => ?_
      exact BindIntegrable.ofDiagonalNormalReturn (parameterEvidence D) (parameterDual D)
        _ envelope related inside True.intro fun _ => objective_admissible X y _

end Examples.Studies.ELBO.Logistic
