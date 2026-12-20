module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.Density.Distributions.Dirichlet
public import RePPL.Inference.Density.Distributions.GammaRealizer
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

/-! # The Dirichlet density as Church code

A model scores a point `w` of the simplex under Dirichlet(`α`) with its log
density `Σᵢ ((αᵢ-1) log wᵢ - lgamma αᵢ) + lgamma (Σᵢ αᵢ)`. The normalizer is
the Dirichlet mass `B(α) = ∏ Γ(αᵢ) / Γ(Σ αᵢ)` (`mass_mul_gammaIntegral`), read
through the `lgamma` row. Every lane of a positive tensor is positive, so the
density's code is the exponential of the log density, with no test on the
point. Its value is Probability's Dirichlet density at the tensor's lanes
(`density_eval`), at every positive tensor, on the simplex or off it.

λCh reduces tensors only over the reals and the nonnegative reals, and a lane's
term reads two tensors, so the sum is unrolled lane by lane (`logWeight`), as
the sampler's `total` is. The concentration's total reuses `total`.

At a call `code dimension concentration` the code realizes
`dirichletCallDensity`, the density `dirichletCallCertificate` names, and
registers under `@[church]` keyed by that density (`dirichletCallRealizer`).
The log density has no registry kind, so it stays a tagged claim
(`dirichletLogDensity_realizes`).
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.DirichletRealizer

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Measurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open RePPL.Inference.Core.Request RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-! ### The density as an exponential -/

/-- `Σᵢ (aᵢ-1) log wᵢ`, the logarithm of the unnormalized density at positive
lanes. -/
noncomputable def powerSum : (count : Nat) → (Fin count → Carrier) → (Fin count → Carrier) → Carrier
  | 0, _, _ => zero
  | count + 1, concentration, point =>
      add (mul (sub (concentration 0) one) (Analysis.Logarithm.logIntegral (point 0)))
        (powerSum count (finTail count concentration) (finTail count point))

/-- `Σᵢ lgamma aᵢ`, the logarithm of the product of the lanes' Gamma
integrals. -/
noncomputable def lgammaSum : (count : Nat) → (Fin count → Carrier) → Carrier
  | 0, _ => zero
  | count + 1, concentration =>
      add (Analysis.lgamma (concentration 0)) (lgammaSum count (finTail count concentration))

/-- At positive lanes the unnormalized density is `exp` of `powerSum`. -/
theorem weight_eq :
    (count : Nat) →
      (concentration point : Fin count → Carrier) →
      (∀ index, lt zero (point index)) →
      Analysis.Dirichlet.weight count concentration point =
        ENNReal.ofReal (Analysis.exp (powerSum count concentration point))
  | 0, _, _, _ => by
      show ENNReal.one = ENNReal.ofReal (Analysis.exp zero)
      rw [Analysis.exp_zero, ENNReal.ofReal_one]
  | count + 1, concentration, point, positive => by
      show ENNReal.mul (Analysis.shapePower (concentration 0) (point 0))
          (Analysis.Dirichlet.weight count (finTail count concentration) (finTail count point)) = _
      rw [weight_eq count (finTail count concentration) (finTail count point) fun index =>
          positive index.succ,
        Analysis.shapePower_of_positive _ (positive 0), Analysis.rpow_of_positive (positive 0),
        ← ofReal_mul (Analysis.exp_positive _).1 (Analysis.exp_positive _).1, ← Analysis.exp_add]
      rfl

/-- At positive lanes the product of the lanes' Gamma integrals is `exp` of
`lgammaSum`. -/
theorem gammaProduct_eq :
    (count : Nat) →
      (concentration : Fin count → Carrier) →
      (∀ index, lt zero (concentration index)) →
      ENNReal.multiplicativeLaws.finProduct count
          (fun index => Analysis.gammaIntegral (concentration index)) =
        ENNReal.ofReal (Analysis.exp (lgammaSum count concentration))
  | 0, _, _ => by
      show ENNReal.one = ENNReal.ofReal (Analysis.exp zero)
      rw [Analysis.exp_zero, ENNReal.ofReal_one]
  | count + 1, concentration, positive => by
      have rest := gammaProduct_eq count (finTail count concentration) fun index =>
        positive index.succ
      show ENNReal.mul (Analysis.gammaIntegral (concentration 0))
          (ENNReal.multiplicativeLaws.finProduct count
            (fun index => Analysis.gammaIntegral (finTail count concentration index))) = _
      rw [rest, ← Analysis.ofReal_gamma (positive 0), ← Analysis.exp_lgamma (positive 0),
        ← ofReal_mul (Analysis.exp_positive _).1 (Analysis.exp_positive _).1, ← Analysis.exp_add]
      rfl

/-- At positive lanes the Dirichlet mass is `exp (Σ lgamma αᵢ - lgamma Σ αᵢ)`. -/
theorem mass_toReal {dimension : Nat} {concentration : Fin (dimension + 1) → Carrier}
    (positive : ∀ index, lt zero (concentration index))
    (totalPositive : lt zero (additiveLaws.finSum (dimension + 1) concentration)) :
    ENNReal.toReal (Analysis.Dirichlet.mass concentration) =
      Analysis.exp (sub (lgammaSum (dimension + 1) concentration)
        (Analysis.lgamma (additiveLaws.finSum (dimension + 1) concentration))) := by
  have identity := Analysis.Dirichlet.mass_mul_gammaIntegral concentration
  rw [gammaProduct_eq _ _ positive,
    ← ENNReal.ofReal_toReal (Analysis.Dirichlet.mass_finite positive),
    ← Analysis.ofReal_gamma totalPositive,
    ← ofReal_mul (ENNReal.toReal_nonnegative _) (Analysis.gamma_nonnegative _)] at identity
  have product := congrArg ENNReal.toReal identity
  rw [ENNReal.toReal_ofReal
      (mul_nonnegative (ENNReal.toReal_nonnegative _) (Analysis.gamma_nonnegative _)),
    ENNReal.toReal_ofReal (Analysis.exp_positive _).1,
    ← Analysis.exp_lgamma totalPositive] at product
  rw [sub_eq_add_neg, Analysis.exp_add, ← product, mul_assoc, ← Analysis.exp_add, add_neg,
    Analysis.exp_zero, mul_one]

/-- At positive lanes the Dirichlet density is the exponential of its log
density. -/
theorem density_eq {dimension : Nat} {concentration point : Fin (dimension + 1) → Carrier}
    (concentrationPositive : ∀ index, lt zero (concentration index))
    (totalPositive : lt zero (additiveLaws.finSum (dimension + 1) concentration))
    (positive : ∀ index, lt zero (point index)) :
    Analysis.Dirichlet.density concentration point =
      ENNReal.ofReal (Analysis.exp (add
        (sub (powerSum (dimension + 1) concentration point)
          (lgammaSum (dimension + 1) concentration))
        (Analysis.lgamma (additiveLaws.finSum (dimension + 1) concentration)))) := by
  unfold Analysis.Dirichlet.density
  rw [mass_toReal concentrationPositive totalPositive, ← Analysis.exp_neg, weight_eq _ _ _ positive,
    ← ofReal_mul (Analysis.exp_positive _).1 (Analysis.exp_positive _).1, ← Analysis.exp_add]
  congr 2
  real_grind

/-! ### The code -/

variable {dimension : Nat}

section Code

variable {context : Ctx}

/-- One lane's term, `(αᵢ-1) log wᵢ - lgamma αᵢ`. -/
@[trust_claim] def laneTerm (concentration point : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension))
    (index : Fin (dimension + 1)) : Val context (.real .all) :=
  ch% (toReal concentration[RePPL.Distributions.Dirichlet.Code.lane index] - 1) * log point[RePPL.Distributions.Dirichlet.Code.lane index] -
    lgamma concentration[RePPL.Distributions.Dirichlet.Code.lane index]

/-- The lanes' terms over the trailing `count + 1` lanes ending at `dimension`. -/
@[trust_claim] def logWeight (concentration point : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)) :
    (count : Nat) → count ≤ dimension → Val context (.real .all)
  | 0, _ => laneTerm concentration point ⟨dimension, Nat.lt_succ_self dimension⟩
  | count + 1, bound =>
      ch% laneTerm concentration point
          ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ +
        logWeight concentration point count (Nat.le_of_succ_le bound)

/-- The log density at a concentration, read at the point at the head of the
context. -/
@[trust_claim] def logDensityValue (concentration : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)) :
    Val (RePPL.Distributions.Dirichlet.Code.Weights dimension :: context) (.real .all) :=
  let concentration := concentration.weaken (RePPL.Distributions.Dirichlet.Code.Weights dimension)
  ch% point ⊢
    logWeight concentration point dimension (Nat.le_refl dimension) +
      lgamma (RePPL.Distributions.Dirichlet.Code.total concentration dimension (Nat.le_refl dimension))

/-- The density at a concentration, as the exponential of the log density. -/
@[trust_claim] def densityValue (concentration : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)) :
    Val (RePPL.Distributions.Dirichlet.Code.Weights dimension :: context) (.real .nonneg) :=
  ch% toNNReal (exp (logDensityValue concentration) : ℝ>0)

end Code

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The lanes' total is measurable where the tensor is. -/
theorem total_measurable {draws : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)} {pure : Pure draws}
    (measurable : ValueMeasurable environment (.tensor [dimension + 1] (.real .positive)) draws
      pure) :
    (count : Nat) → (bound : count ≤ dimension) →
      ∃ pure, ValueMeasurable environment (.real .positive) (RePPL.Distributions.Dirichlet.Code.total draws count bound) pure := by
  have reading : ∀ index : Fin (dimension + 1),
      ∃ pure,
        ValueMeasurable environment (.real .positive) (.tensorIndex draws (RePPL.Distributions.Dirichlet.Code.lane index))
          pure := fun index =>
            ⟨_,
              ValueMeasurable.tensorIndex measurable
                (ValueMeasurable.literal environment (.index [dimension + 1]) (index, ()))⟩
  intro count
  induction count with
  | zero => exact fun _ => reading ⟨dimension, Nat.lt_succ_self dimension⟩
  | succ count rest =>
      exact fun bound =>
        ⟨_,
          ValueMeasurable.binary (.add rfl)
            (reading ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).choose_spec
            (rest (Nat.le_of_succ_le bound)).choose_spec⟩

/-- A positive concentration has a positive total. -/
theorem total_positive (concentration : Shape.Index [dimension + 1] → base.Refined .positive) :
    lt zero (additiveLaws.finSum (dimension + 1) (RePPL.Distributions.Dirichlet.Code.lanes concentration)) := by
  have read := RePPL.Distributions.Dirichlet.Law.total_eval_all
    (draws := (.var .head : Val [RePPL.Distributions.Dirichlet.Code.Weights dimension] (RePPL.Distributions.Dirichlet.Code.Weights dimension))) rfl
    (concentration, ())
  have positive :=
    ((RePPL.Distributions.Dirichlet.Code.total (.var .head : Val [RePPL.Distributions.Dirichlet.Code.Weights dimension] (RePPL.Distributions.Dirichlet.Code.Weights dimension)) dimension
        (Nat.le_refl dimension)).eval
      base (RePPL.Distributions.Dirichlet.Law.total_pure rfl dimension (Nat.le_refl dimension)) (concentration, ())).property
  rw [read] at positive
  simp only [phrase_eval, Var.get] at positive
  exact positive

/-- The lanes' terms are measurable where the two tensors are. -/
theorem logWeight_measurable {concentration point : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)}
    {concentrationPure : Pure concentration} {pointPure : Pure point}
    (concentrationMeasurable : ValueMeasurable environment
      (.tensor [dimension + 1] (.real .positive)) concentration concentrationPure)
    (pointMeasurable : ValueMeasurable environment (.tensor [dimension + 1] (.real .positive)) point
      pointPure) :
    (count : Nat) → (bound : count ≤ dimension) →
      ∃ pure,
        ValueMeasurable environment (.real .all) (logWeight concentration point count bound)
          pure := by
  have term : ∀ index : Fin (dimension + 1),
      ∃ pure,
        ValueMeasurable environment (.real .all) (laneTerm concentration point index)
          pure := fun index =>
            have reading : ∀ {tensor : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)} {pure : Pure tensor},
                ValueMeasurable environment (.tensor [dimension + 1] (.real .positive)) tensor
                    pure →
                  ∃ pure,
                    ValueMeasurable environment (.real .positive)
                      (.tensorIndex tensor (RePPL.Distributions.Dirichlet.Code.lane index)) pure := fun measurable =>
                        ⟨_,
                          ValueMeasurable.tensorIndex measurable
                            (ValueMeasurable.literal environment (.index [dimension + 1])
                              (index, ()))⟩
            ⟨_,
              ValueMeasurable.binary .sub
                (ValueMeasurable.binary (.mul rfl)
                  (ValueMeasurable.binary .sub
                    (ValueMeasurable.unary (.widen (e := .all) rfl)
                      (reading concentrationMeasurable).choose_spec)
                    (ValueMeasurable.literal _ (.real .all) ⟨1, rfl⟩))
                  (ValueMeasurable.unary .log (reading pointMeasurable).choose_spec))
                (ValueMeasurable.unary .lgamma (reading concentrationMeasurable).choose_spec)⟩
  intro count
  induction count with
  | zero => exact fun _ => term ⟨dimension, Nat.lt_succ_self dimension⟩
  | succ count rest =>
      exact fun bound =>
        ⟨_,
          ValueMeasurable.binary (.add rfl)
            (term ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩).choose_spec
            (rest (Nat.le_of_succ_le bound)).choose_spec⟩

/-- The concentration read beneath the point. -/
abbrev Weakened
    (concentration : ChurchValue environment (.tensor [dimension + 1] (.real .positive))) :
    ChurchValue (FirstOrderContext.cons (.tensor [dimension + 1] (.real .positive)) environment)
      (.tensor [dimension + 1] (.real .positive)) :=
  concentration.weaken (.tensor [dimension + 1] (.real .positive))

/-- The log density's code is measurable where the concentration is. -/
theorem logDensityValue_measurable
    (concentration : ChurchValue environment (.tensor [dimension + 1] (.real .positive))) :
    ∃ pure,
      ValueMeasurable
        (FirstOrderContext.cons (.tensor [dimension + 1] (.real .positive)) environment)
        (.real .all) (logDensityValue concentration.value) pure :=
  have weakened : ValueMeasurable
      (FirstOrderContext.cons (.tensor [dimension + 1] (.real .positive)) environment)
      (.tensor [dimension + 1] (.real .positive))
      (concentration.value.weaken (RePPL.Distributions.Dirichlet.Code.Weights dimension))
      (Weakened concentration).evidence.pure := (Weakened concentration).evidence.measurable
  have total := (total_measurable weakened dimension (Nat.le_refl dimension))
  ⟨_,
    ValueMeasurable.binary (.add rfl)
      (logWeight_measurable weakened (ValueMeasurable.var _ .head) dimension
        (Nat.le_refl dimension)).choose_spec
      (ValueMeasurable.unary .lgamma total.choose_spec)⟩

/-- The density at a delivered concentration, as a delivered value over the
point. -/
@[trust_claim] def density
    (concentration : ChurchValue environment (.tensor [dimension + 1] (.real .positive))) :
    ChurchValue (FirstOrderContext.cons (.tensor [dimension + 1] (.real .positive)) environment)
      (.real .nonneg) where
  value := densityValue concentration.value
  evidence :=
    ⟨_,
      ValueMeasurable.unary (.widen rfl)
        (ValueMeasurable.unary .exp (logDensityValue_measurable concentration).choose_spec)⟩

/-- The lanes' terms evaluate to `powerSum` less `lgammaSum` at the trailing lanes. -/
theorem logWeight_eval {concentration point : Val context (RePPL.Distributions.Dirichlet.Code.Weights dimension)}
    (input : Env base context) (concentrationPure : Pure concentration) (pointPure : Pure point) :
    (count : Nat) → (bound : count ≤ dimension) →
      (pure : Pure (logWeight concentration point count bound)) →
      ((logWeight concentration point count bound).eval base pure input).val =
        sub
          (powerSum (count + 1)
            (fun index =>
              RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                ⟨dimension - count + index.1, by omega⟩)
            (fun index =>
              RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                ⟨dimension - count + index.1, by omega⟩))
          (lgammaSum (count + 1) (fun index =>
            RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
              ⟨dimension - count + index.1, by omega⟩))
  | 0, _, _ => by
      simp only [logWeight, laneTerm, RePPL.Distributions.Dirichlet.Code.lane, phrase_eval, BinaryOp.eval, UnaryOp.eval,
        LiteralForm.denote]
      have zeroIndex : (⟨dimension - 0 + (0 : Fin 1).1, by omega⟩ : Fin (dimension + 1)) =
          ⟨dimension, Nat.lt_succ_self dimension⟩ := Fin.ext (by simp)
      have eqPower :
          powerSum 1
            (fun index =>
              RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                ⟨dimension - 0 + index.1, by omega⟩)
            (fun index =>
              RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                ⟨dimension - 0 + index.1, by omega⟩) =
            mul
              (sub (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                  ⟨dimension, Nat.lt_succ_self dimension⟩) one)
              (Analysis.Logarithm.logIntegral (RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                ⟨dimension, Nat.lt_succ_self dimension⟩)) := by
        show add _ zero = _
        dsimp only
        rw [zeroIndex, add_zero]
      have eqGamma :
          lgammaSum 1
            (fun index =>
              RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                ⟨dimension - 0 + index.1, by omega⟩) =
            Analysis.lgamma (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
              ⟨dimension, Nat.lt_succ_self dimension⟩) := by
        show add _ zero = _
        dsimp only
        rw [zeroIndex, add_zero]
      rw [eqPower, eqGamma, RePPL.Inference.Density.Distributions.GammaRealizer.realLiteral_one]
      rfl
  | count + 1, bound, pure => by
      have rest := logWeight_eval input concentrationPure pointPure count
        (Nat.le_of_succ_le bound) (Pure.right pure)
      have lhsEq :
          ((logWeight concentration point (count + 1) bound).eval base pure input).val =
            add
              (sub
                (mul
                  (sub (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                      ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) one)
                  (Analysis.Logarithm.logIntegral (RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                      ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)))
                (Analysis.lgamma (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                    ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)))
              ((logWeight concentration point count (Nat.le_of_succ_le bound)).eval base
                (Pure.right pure) input).val := by
        simp only [logWeight, laneTerm, RePPL.Distributions.Dirichlet.Code.lane, phrase_eval, BinaryOp.eval, UnaryOp.eval,
          LiteralForm.denote, RePPL.Inference.Density.Distributions.GammaRealizer.realLiteral_one]
        rfl
      have concHead :
          (⟨dimension - (count + 1) + (0 : Fin (count + 2)).1, by omega⟩ : Fin (dimension + 1)) =
            ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ := Fin.ext (by simp)
      have concTail :
          finTail (count + 1) (fun index : Fin (count + 2) =>
            RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
              ⟨dimension - (count + 1) + index.1, by omega⟩) =
          (fun index : Fin (count + 1) =>
            RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
              ⟨dimension - count + index.1, by omega⟩) :=
        funext fun index =>
          congrArg (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input))
            (Fin.ext (by
              change dimension - (count + 1) + index.succ.1 = dimension - count + index.1
              rw [Fin.val_succ]
              omega))
      have pointTail :
          finTail (count + 1) (fun index : Fin (count + 2) =>
            RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
              ⟨dimension - (count + 1) + index.1, by omega⟩) =
          (fun index : Fin (count + 1) =>
            RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
              ⟨dimension - count + index.1, by omega⟩) :=
        funext fun index =>
          congrArg (RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input))
            (Fin.ext (by
              change dimension - (count + 1) + index.succ.1 = dimension - count + index.1
              rw [Fin.val_succ]
              omega))
      have rhsEq :
          sub
            (powerSum (count + 2)
              (fun index => RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                ⟨dimension - (count + 1) + index.1, by omega⟩)
              (fun index => RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                ⟨dimension - (count + 1) + index.1, by omega⟩))
            (lgammaSum (count + 2)
              (fun index => RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                ⟨dimension - (count + 1) + index.1, by omega⟩)) =
          sub
            (add
              (mul
                (sub (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                    ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩) one)
                (Analysis.Logarithm.logIntegral (RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                    ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)))
              (powerSum (count + 1)
                (fun index => RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                  ⟨dimension - count + index.1, by omega⟩)
                (fun index => RePPL.Distributions.Dirichlet.Code.lanes (point.eval base pointPure input)
                  ⟨dimension - count + index.1, by omega⟩)))
            (add
              (Analysis.lgamma (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                  ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩))
              (lgammaSum (count + 1)
                (fun index => RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval base concentrationPure input)
                  ⟨dimension - count + index.1, by omega⟩))) := by
        show sub (add _ _) (add _ _) = sub (add _ _) (add _ _)
        dsimp only
        rw [concHead, concTail, pointTail]
      rw [lhsEq, rest, rhsEq]
      have rearrange : ∀ scale logPoint logGamma power gammas : Carrier,
          add (sub (mul (sub scale one) logPoint) logGamma) (sub power gammas) =
            sub (add (mul (sub scale one) logPoint) power) (add logGamma gammas) := by
        intro scale logPoint logGamma power gammas
        real_grind
      exact rearrange _ _ _ _ _

/-- The log density's code is `powerSum` less `lgammaSum` plus the
concentration total's `lgamma`, at the lanes. -/
theorem logDensityValue_eval
    (concentration : ChurchValue environment (.tensor [dimension + 1] (.real .positive)))
    (pure : Pure (logDensityValue concentration.value))
    (point : Shape.Index [dimension + 1] → base.Refined .positive) (input : Env base context) :
    ((logDensityValue concentration.value).eval base pure (point, input)).val =
      add
        (sub (powerSum (dimension + 1) (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval input)) (RePPL.Distributions.Dirichlet.Code.lanes point))
          (lgammaSum (dimension + 1) (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval input))))
        (Analysis.lgamma
          (additiveLaws.finSum (dimension + 1) (RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval input)))) := by
  have read : ∀ pure,
      Phrase.eval base (Phrase.weaken (RePPL.Distributions.Dirichlet.Code.Weights dimension) concentration.value) pure
          (point, input) = concentration.eval input := fun _ =>
            concentration.weaken_eval (.tensor [dimension + 1] (.real .positive)) point input
  have weakenedPure : Pure (concentration.value.weaken (RePPL.Distributions.Dirichlet.Code.Weights dimension)) :=
    (Weakened concentration).evidence.pure
  simp only [logDensityValue, phrase_eval, BinaryOp.eval, UnaryOp.eval]
  show add ((logWeight _ _ dimension (Nat.le_refl dimension)).eval base (Pure.left pure) (point, input)).val
      (Analysis.lgamma
        ((RePPL.Distributions.Dirichlet.Code.total _ dimension (Nat.le_refl dimension)).eval base (Pure.right pure) (point, input)).val) = _
  rw [logWeight_eval (context := RePPL.Distributions.Dirichlet.Code.Weights dimension :: context) (point, input) weakenedPure rfl
      dimension (Nat.le_refl dimension) (Pure.left pure),
    RePPL.Distributions.Dirichlet.Law.total_eval_all weakenedPure (point, input)]
  have idxId : ∀ {α : Type} (f : Fin (dimension + 1) → α),
      (fun index : Fin (dimension + 1) =>
        f ⟨dimension - dimension + index.1, by omega⟩) = f := fun f =>
    funext fun index => congrArg f (Fin.ext (by simp))
  simp only [read, phrase_eval, Var.get]
  rw [idxId _, idxId _]
  rfl

/-- The density's code is Probability's Dirichlet density at the lanes, at every
positive tensor. -/
theorem density_eval
    (concentration : ChurchValue environment (.tensor [dimension + 1] (.real .positive)))
    (point : Shape.Index [dimension + 1] → base.Refined .positive) (input : Env base context) :
    ENNReal.finite ((density concentration).eval (point, input)) =
      RePPL.Inference.Density.Distributions.Dirichlet.tensorDensity (concentration.eval input) point := by
  show ENNReal.finite (Phrase.eval base (densityValue concentration.value) _ (point, input)) = _
  simp only [densityValue, phrase_eval]
  show ENNReal.finite (UnaryOp.eval base (.widen (d := .positive) (e := .nonneg) rfl)
      (UnaryOp.eval base .exp
        ((logDensityValue concentration.value).eval base
          (logDensityValue_measurable concentration).choose (point, input)))) = _
  rw [RePPL.Inference.Density.Distributions.GammaRealizer.finite_expWeight]
  apply Eq.trans (congrArg (fun value => ENNReal.ofReal (Analysis.exp value))
    (logDensityValue_eval concentration (logDensityValue_measurable concentration).choose point
      input))
  unfold RePPL.Inference.Density.Distributions.Dirichlet.tensorDensity
  rw [density_eq (concentration := RePPL.Distributions.Dirichlet.Code.lanes (concentration.eval input))
      (point := RePPL.Distributions.Dirichlet.Code.lanes point) (fun index => (concentration.eval input (index, ())).property)
      (total_positive (concentration.eval input)) (fun index => (point (index, ())).property)]

/-- A call's density as Church code: `densityValue` at the call's
concentration. -/
@[church, macro_inline, trust_claim]
def dirichletCallRealizer {concentration : context ⊢ ℝ>0^[dimension + 1]}
    {evidence : ValueEvidence environment (.tensor [dimension + 1] (.real .positive)) concentration}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.tensor [dimension + 1] (.real .positive)) encode)
      (RePPL.Inference.Density.Distributions.Dirichlet.dirichletCallDensity evidence encode) :=
  densityCodeRealizer (density ⟨concentration, evidence⟩).toCode
    (fun pair => (density ⟨concentration, evidence⟩).eval (densityEncode encode pair))
    ((density ⟨concentration, evidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point => density_eval ⟨concentration, evidence⟩ point (encode parameter))

end Call

/-! ### The log density -/

/-- The log density as Church code over a point and a concentration, the point
at the head. -/
@[trust_claim] def dirichletLogDensity (dimension : Nat) :
    Val [RePPL.Distributions.Dirichlet.Code.Weights dimension, RePPL.Distributions.Dirichlet.Code.Weights dimension] (.real .all) :=
  logDensityValue (ch% concentration ⊢ concentration)

/-- The code is the logarithm of the Dirichlet density at every positive
tensor. -/
@[trust_claim] theorem dirichletLogDensity_realizes (pure : Pure (dirichletLogDensity dimension))
    (point concentration : Shape.Index [dimension + 1] → base.Refined .positive) :
    ((dirichletLogDensity dimension).eval base pure (point, concentration, ())).val =
      Analysis.Logarithm.logIntegral
        (ENNReal.toReal (RePPL.Inference.Density.Distributions.Dirichlet.tensorDensity concentration point)) := by
  unfold RePPL.Inference.Density.Distributions.Dirichlet.tensorDensity
  rw [density_eq (concentration := RePPL.Distributions.Dirichlet.Code.lanes concentration) (point := RePPL.Distributions.Dirichlet.Code.lanes point)
      (fun index => (concentration (index, ())).property) (total_positive concentration)
      (fun index => (point (index, ())).property),
    ENNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.log_exp]
  exact (logDensityValue_eval (environment := RePPL.Distributions.Dirichlet.Code.weightsEnvironment dimension)
      ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩ pure point (concentration, ())).trans
    (by simp only [ChurchValue.eval, phrase_eval, Var.get] <;> rfl)

end RePPL.Inference.Density.Distributions.DirichletRealizer

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
