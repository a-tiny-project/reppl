module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Conjugate
public import RePPL.Distributions.Normal.Likelihood
public import Probability.Real.Grind.Basic
import Probability.Real.Grind
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Statistic

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Types RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable.Substitution RePPL.Distributions.Normal.Formula RePPL.Distributions.Normal.Likelihood
open Probability Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Measure hiding zero add add_zero
open Probability.Measure.Real

/-! ### The sequential step -/

/-- A state: the Normal parameters of the mean and the evidence so far. -/
abbrev State : Ty := .product (.product (.real .all) (.real .positive)) (.real .nonneg)

/-- The conjugate problem at the state's parameters, the likelihood variance
and one observation. -/
@[reducible] def problem (parameters : Normal.Typed) (variance : base.Refined .positive)
    (observation : Carrier) : Normal.Conjugate.Parameters :=
  ⟨((observation, parameters.1.val), (parameters.2.val, variance.val)), parameters.2.property,
    variance.property⟩

/-- One observation's step on a state: the posterior parameters, and the
evidence times the observation's predictive density. -/
noncomputable def update (variance : base.Refined .positive) (state : (space State).Carrier)
    (observation : Carrier) : (space State).Carrier :=
  ((⟨Normal.Conjugate.posteriorMeanValue (problem state.1 variance observation), trivial⟩,
      ⟨Normal.Conjugate.posteriorVarianceValue (problem state.1 variance observation),
        (Normal.Conjugate.posteriorParameters (problem state.1 variance observation)).property⟩),
    NNReal.mul state.2 (Normal.Conjugate.evidence (problem state.1 variance observation)))

/-- One observation: the Normal law scored by its likelihood is the evidence
times the Normal law at the posterior parameters. -/
theorem update_law (variance : base.Refined .positive) (state : (space State).Carrier)
    (observation : Carrier) :
    (Normal.kernel (Normal.decode state.1)).withDensity
        (fun latent => ENNReal.finite (Analysis.Gaussian.density latent variance.val observation)) =
      smul (ENNReal.finite (Normal.Conjugate.evidence (problem state.1 variance observation)))
        (Normal.kernel (Normal.decode (update variance state observation).1)) :=
  Normal.Conjugate.unnormalizedPosterior_apply (problem state.1 variance observation)

variable (priorVariance variance : base.Refined .positive)

/-! ### The statistic -/

/-- The posterior precision after `count` observations, `1/v₀ + c/v`. -/
noncomputable def precision (count : Nat) : Carrier :=
  add (div one priorVariance.val) (div (selection.ofRat (count : Rat)) variance.val)

theorem precision_positive (count : Nat) : lt zero (precision priorVariance variance count) := by
  have sum := add_lt_add_le (div_positive one_positive priorVariance.property)
    (div_nonnegative (ofRat_nat_nonnegative count) (le_of_lt variance.property))
  rwa [add_zero] at sum

/-- The posterior parameters after `count` observations summing to `total`:
mean `s/v/λ` and variance `1/λ`. -/
noncomputable def parameters (count : Nat) (total : Carrier) : Normal.Typed :=
  (⟨div (div total variance.val) (precision priorVariance variance count), trivial⟩,
    ⟨div one (precision priorVariance variance count),
      div_positive one_positive (precision_positive priorVariance variance count)⟩)

/-- The predictive density of `observation` after `count` observations summing
to `total`: the Normal density at the posterior mean and variance `1/λ + v`. -/
noncomputable def predictive (count : Nat) (total observation : Carrier) : NNReal :=
  Analysis.Gaussian.density (parameters priorVariance variance count total).1.val
    (add (parameters priorVariance variance count total).2.val variance.val) observation

/-- The statistic: a count, a sum and the evidence so far. -/
abbrev Stat : Type := Nat × Carrier × NNReal

/-- The statistic's step at one observation. -/
noncomputable def grow (stat : Stat) (observation : Carrier) : Stat :=
  (stat.1 + 1, add stat.2.1 observation,
    NNReal.mul stat.2.2 (predictive priorVariance variance stat.1 stat.2.1 observation))

/-- A statistic read as a state. -/
noncomputable def closed (stat : Stat) : (space State).Carrier :=
  (parameters priorVariance variance stat.1 stat.2.1, stat.2.2)

/-- The empty statistic is the prior: mean zero, variance `v₀` and evidence one. -/
theorem closed_empty :
    closed priorVariance variance (0, zero, NNReal.one) =
      ((⟨zero, trivial⟩, priorVariance), NNReal.one) := by
  have nonzero : priorVariance.val ≠ zero := ne_zero_of_positive priorVariance.property
  have vNonzero : variance.val ≠ zero := ne_zero_of_positive variance.property
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl
  · show div (div zero variance.val) _ = zero
    rw [zero_div, zero_div]
  · show div one
        (add (div one priorVariance.val) (div (selection.ofRat ((0 : Nat) : Rat)) variance.val)) =
      priorVariance.val
    rw [show ((0 : Nat) : Rat) = 0 by simp, ofRat_zero]
    real_grind

/-- One observation moves the closed state as the statistic moves. -/
@[trust_claim] theorem update_closed (stat : Stat) (observation : Carrier) :
    update variance (closed priorVariance variance stat) observation =
      closed priorVariance variance (grow priorVariance variance stat observation) := by
  obtain ⟨count, total, evidence⟩ := stat
  have before := precision_positive priorVariance variance count
  have after := precision_positive priorVariance variance (count + 1)
  have succ : precision priorVariance variance (count + 1) =
      add (precision priorVariance variance count) (div one variance.val) := by
    unfold precision
    rw [Rat.natCast_add, Rat.natCast_ofNat, ofRat_add, ofRat_one]
    real_grind
  have v0 := ne_zero_of_positive priorVariance.property
  have v := ne_zero_of_positive variance.property
  have lambda := ne_zero_of_positive before
  have lambda' := ne_zero_of_positive after
  have summed : add (div one (precision priorVariance variance count)) variance.val ≠ zero :=
    ne_zero_of_positive (add_positive (div_positive one_positive before) variance.property)
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) rfl
  · show div
        (add (mul (div one (precision priorVariance variance count)) observation)
          (mul variance.val
            (div (div total variance.val) (precision priorVariance variance count))))
        (add (div one (precision priorVariance variance count)) variance.val) =
      div (div (add total observation) variance.val) (precision priorVariance variance (count + 1))
    rw [succ] at lambda' ⊢
    revert lambda lambda' summed
    generalize precision priorVariance variance count = l
    intro lambda lambda' summed
    real_grind
  · show div (mul (div one (precision priorVariance variance count)) variance.val)
        (add (div one (precision priorVariance variance count)) variance.val) =
      div one (precision priorVariance variance (count + 1))
    rw [succ] at lambda' ⊢
    revert lambda lambda' summed
    generalize precision priorVariance variance count = l
    intro lambda lambda' summed
    real_grind

/-- A fold of `update` from a closed state is the closed state of the
statistic's fold. -/
@[trust_claim] theorem foldl_update (observations : List Carrier) (stat : Stat) :
    observations.foldl (update variance) (closed priorVariance variance stat) =
      closed priorVariance variance (observations.foldl (grow priorVariance variance) stat) := by
  induction observations generalizing stat with
  | nil => rfl
  | cons observation rest induction =>
      simp only [List.foldl_cons]
      rw [update_closed]
      exact induction _

/-! ### The law of a list of observations -/

/-- The likelihood of a list of observations at a latent mean. -/
noncomputable def likelihood (observations : List Carrier) (latent : Carrier) : ENNReal :=
  observations.foldr
    (fun observation rest =>
      ENNReal.mul (ENNReal.finite (Analysis.Gaussian.density latent variance.val observation)) rest)
    ENNReal.one

omit priorVariance in
theorem density_measurable (observation : Carrier) :
    ENNRealMeasurable borel fun latent =>
      ENNReal.finite (Analysis.Gaussian.density latent variance.val observation) :=
  ENNRealMeasurable.comp
    (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Analysis.Gaussian.density triple.1.1 triple.1.2 triple.2))
    (before := fun latent => ((latent, variance.val), observation))
    Analysis.Gaussian.density_measurable
    (Space.pair_measurable
      (Space.pair_measurable (MeasurableMap.identity borel)
        (MeasurableMap.constant _ borel variance.val))
      (MeasurableMap.constant _ borel observation))

omit priorVariance in
theorem likelihood_measurable (observations : List Carrier) :
    ENNRealMeasurable borel (likelihood variance observations) := by
  induction observations with
  | nil => exact ENNRealMeasurable.constant _ _
  | cons observation rest induction =>
      exact ENNRealMeasurable.mul (density_measurable variance observation) induction

/-- Reweighting a scaled measure scales the reweighted measure. -/
theorem withDensity_smul {alpha : Type} {base : Space alpha} (measure : Measure base)
    (factor : ENNReal) {density : alpha → ENNReal} (measurable : ENNRealMeasurable base density) :
    (smul factor measure).withDensity density = smul factor (measure.withDensity density) := by
  rw [← withDensity_const,
    Measure.withDensity_withDensity _ (ENNRealMeasurable.constant _ _) measurable,
    smul_withDensity _ _ measurable]

omit priorVariance in
/-- Every list of observations: the scaled Normal law scored by their
likelihood is the final evidence times the Normal law at the final state. -/
@[trust_claim] theorem foldl_update_law (observations : List Carrier)
    (state : (space State).Carrier) :
    smul (ENNReal.finite state.2)
        ((Normal.kernel (Normal.decode state.1)).withDensity (likelihood variance observations)) =
      smul (ENNReal.finite (observations.foldl (update variance) state).2)
        (Normal.kernel (Normal.decode (observations.foldl (update variance) state).1)) := by
  induction observations generalizing state with
  | nil =>
      show smul _ ((Normal.kernel _).withDensity fun _ => ENNReal.one) = _
      rw [withDensity_one]
      rfl
  | cons observation rest induction =>
      show smul _
          ((Normal.kernel _).withDensity fun latent =>
            ENNReal.mul (ENNReal.finite (Analysis.Gaussian.density latent variance.val observation))
              (likelihood variance rest latent)) = _
      rw [← Measure.withDensity_withDensity _ (density_measurable variance observation)
          (likelihood_measurable variance rest),
        update_law, withDensity_smul _ _ (likelihood_measurable variance rest), smul_smul]
      exact induction (update variance state observation)

/-- The statistic's fold counts the observations. -/
theorem foldl_grow_count (observations : List Carrier) (stat : Stat) :
    (observations.foldl (grow priorVariance variance) stat).1 = stat.1 + observations.length := by
  induction observations generalizing stat with
  | nil => rfl
  | cons observation rest induction =>
      rw [List.foldl_cons, induction, List.length_cons]
      show stat.1 + 1 + rest.length = _
      omega

/-- The statistic's fold sums the observations. -/
theorem foldl_grow_total (observations : List Carrier) (stat : Stat) :
    (observations.foldl (grow priorVariance variance) stat).2.1 =
      observations.foldl add stat.2.1 := by
  induction observations generalizing stat with
  | nil => rfl
  | cons observation rest induction =>
      rw [List.foldl_cons, induction]
      rfl

/-- The prior scored by a list's likelihood is the statistic's evidence times
the Normal law at the list's count and sum. -/
@[trust_claim] theorem foldl_law (observations : List Carrier) :
    (Normal.kernel (Normal.decode (⟨zero, trivial⟩, priorVariance))).withDensity
        (likelihood variance observations) =
      smul
        (ENNReal.finite
          (observations.foldl (grow priorVariance variance) (0, zero, NNReal.one)).2.2)
        (Normal.kernel (Normal.decode (parameters priorVariance variance observations.length
          (observations.foldl add zero)))) := by
  have law := foldl_update_law variance observations ((⟨zero, trivial⟩, priorVariance), NNReal.one)
  rw [show observations.foldl (update variance) ((⟨zero, trivial⟩, priorVariance), NNReal.one) =
      closed priorVariance variance
        (observations.foldl (grow priorVariance variance) (0, zero, NNReal.one)) by
      rw [← foldl_update, closed_empty]] at law
  change smul ENNReal.one _ = _ at law
  rw [one_smul] at law
  refine law.trans ?_
  show smul _
      (Normal.kernel (Normal.decode (parameters priorVariance variance
        (observations.foldl (grow priorVariance variance) (0, zero, NNReal.one)).1
        (observations.foldl (grow priorVariance variance) (0, zero, NNReal.one)).2.1))) = _
  rw [foldl_grow_count, foldl_grow_total, Nat.zero_add]
  rfl

/-! ### The statistic in Church -/

/-- The predictive density in `reference.c`'s operation order: the precision
`λ = 1/v₀ + c/v`, the mean `s/v/λ`, the variance `1/λ + v`, and the Gaussian
formula at the observation. -/
@[trust_claim] ch def predictiveCode (v0 : ℝ>0) (v : ℝ>0) (c : ℕ) (s : ℝ) (y : ℝ) ⊢ ℝ>0 :=
  gaussianFormula y (s / v / (1 / v0 + toNNReal (toReal c / v))) (1 / (1 / v0 + toNNReal (toReal c / v)) + v)

/-- The count and the sum after one observation. -/
@[trust_claim] ch def growCode (c : ℕ) (s : ℝ) (y : ℝ) ⊢ ℕ × ℝ := (c + 1, s + y)

/-- The context of `predictiveCode`'s body. -/
private abbrev PredictiveContext : List Ty :=
  [.real .all, .real .all, .nat, .real .positive, .real .positive]

/-- The body's posterior precision `1/v₀ + c/v`. -/
private def precisionCode : Val PredictiveContext (.real .positive) :=
  ch% priorVariance, variance, count, total, point ⊢
    (1 : ℝ>0) / priorVariance + toNNReal (toReal count / variance)

/-- The body's posterior mean `s/v/λ`. -/
private def meanCode : Val PredictiveContext (.real .all) :=
  ch% priorVariance, variance, count, total, point ⊢ total / variance / precisionCode

/-- The body's predictive variance `1/λ + v`. -/
private def varianceCode : Val PredictiveContext (.real .positive) :=
  ch% priorVariance, variance, count, total, point ⊢ (1 : ℝ>0) / precisionCode + variance

/-- The code's precision is `precision`. -/
private theorem precisionCode_eval (y total : Carrier) (count : Nat) :
    (precisionCode.eval base rfl
        (⟨y, trivial⟩, ⟨total, trivial⟩, count, variance, priorVariance, ())).val =
      precision priorVariance variance count := by
  simp only [precisionCode, phrase_eval, Var.get]
  show add (div (selection.ofRat 1) priorVariance.val)
      (NNReal.ofReal (div (selection.ofRat (count : Rat)) variance.val)).val = _
  have within : (NNReal.ofReal (div (selection.ofRat (count : Rat)) variance.val)).val =
      div (selection.ofRat (count : Rat)) variance.val :=
    NNReal.toReal_ofReal
      (div_nonnegative (ofRat_nat_nonnegative count) (le_of_lt variance.property))
  rw [within, ofRat_one]
  rfl

/-- The code's value is `predictive`. -/
@[trust_claim] theorem predictiveCode_eval (pure : Pure predictiveCode) (y total : Carrier)
    (count : Nat) :
    UnaryOp.eval base (.widen (e := .nonneg) rfl)
        (predictiveCode.eval base pure
          (⟨y, trivial⟩, ⟨total, trivial⟩, count, variance, priorVariance, ())) =
      predictive priorVariance variance count total y := by
  refine (gaussianFormula_eval (Val.var .head : Val PredictiveContext (.real .all))
      meanCode varianceCode rfl rfl rfl pure
      (⟨y, trivial⟩, ⟨total, trivial⟩, count, variance, priorVariance, ())).trans ?_
  simp only [meanCode, varianceCode, phrase_eval, Var.get]
  show Analysis.Gaussian.density
      (div (div total variance.val)
        (precisionCode.eval base rfl
          (⟨y, trivial⟩, ⟨total, trivial⟩, count, variance, priorVariance, ())).val)
      (add
        (div (selection.ofRat 1)
          (precisionCode.eval base rfl
            (⟨y, trivial⟩, ⟨total, trivial⟩, count, variance, priorVariance, ())).val)
        variance.val)
      y = _
  rw [precisionCode_eval, ofRat_one]
  rfl

/-- The code's value is the count and sum of `grow`. -/
@[trust_claim] theorem growCode_eval (pure : Pure growCode) (y total : Carrier) (count : Nat)
    (evidence : NNReal) :
    growCode.eval base pure (⟨y, trivial⟩, ⟨total, trivial⟩, count, ()) =
      ((grow priorVariance variance (count, total, evidence) y).1,
        (⟨(grow priorVariance variance (count, total, evidence) y).2.1, trivial⟩ : base.Refined
          .all)) := by
  simp only [growCode, phrase_eval, Var.get]
  rfl

end RePPL.Distributions.Normal.Statistic

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
