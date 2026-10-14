import RePPL.Distributions.Dirichlet.Density
import RePPL.Distributions.Gamma.Realizer
import Trust.Claim

/-! # The Dirichlet density as Church code

A model scores a point `w` of the simplex under Dirichlet(`α`) with its log
density `Σᵢ ((αᵢ-1) log wᵢ - lgamma αᵢ) + lgamma (Σᵢ αᵢ)`. The normalizer is
the Dirichlet mass `B(α) = ∏ Γ(αᵢ) / Γ(Σ αᵢ)` (`mass_mul_gammaIntegral`), read
through the `lgamma` row. Every lane of a positive tensor is positive, so the
density's code is the exponential of the log density, with no test on the
point. Its value is Problib's Dirichlet density at the tensor's lanes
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

namespace RePPL.Distributions.Dirichlet

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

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
theorem weight_eq : (count : Nat) → (concentration point : Fin count → Carrier) →
    (∀ index, lt zero (point index)) →
    Analysis.Dirichlet.weight count concentration point =
      ENNReal.ofReal (Analysis.exp (powerSum count concentration point))
  | 0, _, _, _ => by
    show ENNReal.one = ENNReal.ofReal (Analysis.exp zero)
    rw [Analysis.exp_zero, ENNReal.ofReal_one]
  | count + 1, concentration, point, positive => by
    show ENNReal.mul (Analysis.shapePower (concentration 0) (point 0))
        (Analysis.Dirichlet.weight count (finTail count concentration) (finTail count point)) = _
    rw [weight_eq count (finTail count concentration) (finTail count point)
        fun index => positive index.succ,
      Analysis.shapePower_of_positive _ (positive 0), Analysis.rpow_of_positive (positive 0),
      ← ofReal_mul (Analysis.exp_positive _).1 (Analysis.exp_positive _).1, ← Analysis.exp_add]
    rfl

/-- At positive lanes the product of the lanes' Gamma integrals is `exp` of
`lgammaSum`. -/
theorem gammaProduct_eq : (count : Nat) → (concentration : Fin count → Carrier) →
    (∀ index, lt zero (concentration index)) →
    ENNReal.multiplicativeLaws.finProduct count
        (fun index => Analysis.gammaIntegral (concentration index)) =
      ENNReal.ofReal (Analysis.exp (lgammaSum count concentration))
  | 0, _, _ => by
    show ENNReal.one = ENNReal.ofReal (Analysis.exp zero)
    rw [Analysis.exp_zero, ENNReal.ofReal_one]
  | count + 1, concentration, positive => by
    have rest := gammaProduct_eq count (finTail count concentration) fun index => positive index.succ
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
  rw [ENNReal.toReal_ofReal (mul_nonnegative (ENNReal.toReal_nonnegative _)
      (Analysis.gamma_nonnegative _)),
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
        (sub (powerSum (dimension + 1) concentration point) (lgammaSum (dimension + 1) concentration))
        (Analysis.lgamma (additiveLaws.finSum (dimension + 1) concentration)))) := by
  unfold Analysis.Dirichlet.density
  rw [mass_toReal concentrationPositive totalPositive, ← Analysis.exp_neg,
    weight_eq _ _ _ positive,
    ← ofReal_mul (Analysis.exp_positive _).1 (Analysis.exp_positive _).1, ← Analysis.exp_add]
  congr 2
  real_grind

/-! ### The code -/

variable {dimension : Nat}

section Code

variable {context : Ctx}

/-- One lane's term, `(αᵢ-1) log wᵢ - lgamma αᵢ`. -/
@[trust_claim] def laneTerm (concentration point : Val context (Weights dimension))
    (index : Fin (dimension + 1)) : Val context .real :=
  .realSub
    (.realMul (.realSub (.positiveToReal (.tensorIndex concentration (lane index))) (.real 1))
      (.logPositive (.tensorIndex point (lane index))))
    (.lgamma (.tensorIndex concentration (lane index)))

/-- The lanes' terms over the lanes `pick 0, …, pick count`, summed right to
left. -/
@[trust_claim] def logWeight (concentration point : Val context (Weights dimension)) :
    (count : Nat) → (Fin (count + 1) → Fin (dimension + 1)) → Val context .real
  | 0, pick => laneTerm concentration point (pick 0)
  | count + 1, pick => .realAdd (laneTerm concentration point (pick 0))
      (logWeight concentration point count fun index => pick index.succ)

/-- The log density at a concentration, read at the point at the head of the
context. -/
@[trust_claim] def logDensityValue (concentration : Val context (Weights dimension)) :
    Val (Weights dimension :: context) .real :=
  .realAdd (logWeight (concentration.weaken (Weights dimension)) (.var .head) dimension id)
    (.lgamma (total (concentration.weaken (Weights dimension)) dimension id))

/-- The density at a concentration, as the exponential of the log density. -/
@[trust_claim] def densityValue (concentration : Val context (Weights dimension)) :
    Val (Weights dimension :: context) .nnreal :=
  .positiveToNNReal (.expPositive (logDensityValue concentration))

end Code

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The lanes' total is measurable where the tensor is. -/
theorem total_measurable {draws : Val context (Weights dimension)} {pure : Pure draws}
    (measurable : ValueMeasurable environment (.tensor [dimension + 1] .positive) draws pure) :
    (count : Nat) → (pick : Fin (count + 1) → Fin (dimension + 1)) →
      ∃ pure, ValueMeasurable environment .positive (total draws count pick) pure := by
  have reading : ∀ index : Fin (dimension + 1), ∃ pure,
      ValueMeasurable environment .positive (.tensorIndex draws (lane index)) pure :=
    fun index => ⟨_, ValueMeasurable.tensorIndex measurable
      (ValueMeasurable.literal environment (.index [dimension + 1]) (index, ()))⟩
  intro count
  induction count with
  | zero => exact fun pick => reading (pick 0)
  | succ count rest =>
      exact fun pick => ⟨_, ValueMeasurable.positiveAdd (reading (pick 0)).choose_spec
        (rest fun index => pick index.succ).choose_spec⟩

/-- A positive concentration has a positive total. -/
theorem total_positive (concentration : Shape.Index [dimension + 1] → base.positive) :
    lt zero (additiveLaws.finSum (dimension + 1) (lanes concentration)) := by
  have read := total_eval (draws := (.var .head : Val [Weights dimension] (Weights dimension))) rfl
    (concentration, ()) dimension id
  have positive := ((total (.var .head : Val [Weights dimension] (Weights dimension)) dimension id).eval
    base (total_pure rfl dimension id) (concentration, ())).property
  rw [read] at positive
  exact positive

/-- The lanes' terms are measurable where the two tensors are. -/
theorem logWeight_measurable {concentration point : Val context (Weights dimension)}
    {concentrationPure : Pure concentration} {pointPure : Pure point}
    (concentrationMeasurable : ValueMeasurable environment (.tensor [dimension + 1] .positive)
      concentration concentrationPure)
    (pointMeasurable : ValueMeasurable environment (.tensor [dimension + 1] .positive) point pointPure) :
    (count : Nat) → (pick : Fin (count + 1) → Fin (dimension + 1)) →
      ∃ pure, ValueMeasurable environment .real (logWeight concentration point count pick) pure := by
  have term : ∀ index : Fin (dimension + 1),
      ∃ pure, ValueMeasurable environment .real (laneTerm concentration point index) pure :=
    fun index =>
      have reading : ∀ {tensor : Val context (Weights dimension)} {pure : Pure tensor},
          ValueMeasurable environment (.tensor [dimension + 1] .positive) tensor pure →
          ∃ pure, ValueMeasurable environment .positive (.tensorIndex tensor (lane index)) pure :=
        fun measurable => ⟨_, ValueMeasurable.tensorIndex measurable
          (ValueMeasurable.literal environment (.index [dimension + 1]) (index, ()))⟩
      ⟨_, ValueMeasurable.realSub
        (ValueMeasurable.realMul
          (ValueMeasurable.realSub
            (ValueMeasurable.positiveToReal (reading concentrationMeasurable).choose_spec)
            (ValueMeasurable.real _ _))
          (ValueMeasurable.logPositive (reading pointMeasurable).choose_spec))
        (ValueMeasurable.lgamma (reading concentrationMeasurable).choose_spec)⟩
  intro count
  induction count with
  | zero => exact fun pick => term (pick 0)
  | succ count rest =>
      exact fun pick => ⟨_, ValueMeasurable.realAdd (term (pick 0)).choose_spec
        (rest fun index => pick index.succ).choose_spec⟩

/-- The concentration read beneath the point. -/
abbrev Weakened (concentration : ChurchValue environment (.tensor [dimension + 1] .positive)) :
    ChurchValue (FirstOrderContext.cons (.tensor [dimension + 1] .positive) environment)
      (.tensor [dimension + 1] .positive) :=
  concentration.weaken (.tensor [dimension + 1] .positive)

/-- The log density's code is measurable where the concentration is. -/
theorem logDensityValue_measurable
    (concentration : ChurchValue environment (.tensor [dimension + 1] .positive)) :
    ∃ pure, ValueMeasurable (FirstOrderContext.cons (.tensor [dimension + 1] .positive) environment)
      .real (logDensityValue concentration.value) pure :=
  have weakened : ValueMeasurable (FirstOrderContext.cons (.tensor [dimension + 1] .positive) environment)
      (.tensor [dimension + 1] .positive) (concentration.value.weaken (Weights dimension))
      (Weakened concentration).evidence.pure :=
    (Weakened concentration).evidence.measurable
  have total := (total_measurable weakened dimension id)
  ⟨_, ValueMeasurable.realAdd
    (logWeight_measurable weakened (ValueMeasurable.var _ .head) dimension id).choose_spec
    (ValueMeasurable.lgamma total.choose_spec)⟩

/-- The density at a delivered concentration, as a delivered value over the
point. -/
@[trust_claim] def density (concentration : ChurchValue environment (.tensor [dimension + 1] .positive)) :
    ChurchValue (FirstOrderContext.cons (.tensor [dimension + 1] .positive) environment) .nnreal where
  value := densityValue concentration.value
  evidence :=
    ⟨_, ValueMeasurable.positiveToNNReal (ValueMeasurable.expPositive
      (logDensityValue_measurable concentration).choose_spec)⟩

/-- The lanes' terms evaluate to `powerSum` less `lgammaSum` at the picked
lanes. -/
theorem logWeight_eval {concentration point : Val context (Weights dimension)}
    (input : Env base context) (concentrationPure : Pure concentration) (pointPure : Pure point) :
    (count : Nat) → (pick : Fin (count + 1) → Fin (dimension + 1)) →
    (pure : Pure (logWeight concentration point count pick)) →
    (logWeight concentration point count pick).eval base pure input =
      sub (powerSum (count + 1) (fun index => lanes (concentration.eval base concentrationPure input) (pick index))
          (fun index => lanes (point.eval base pointPure input) (pick index)))
        (lgammaSum (count + 1) (fun index => lanes (concentration.eval base concentrationPure input) (pick index)))
  | 0, pick, _ => by
    show sub (mul (sub _ (base.realLiteral 1)) _) _ = _
    rw [Gamma.realLiteral_one]
    show _ = sub (add _ zero) (add _ zero)
    rw [add_zero, add_zero]
    rfl
  | count + 1, pick, pure => by
    have rest := logWeight_eval input concentrationPure pointPure count (fun index => pick index.succ)
      (Pure.right pure)
    show add (sub (mul (sub _ (base.realLiteral 1)) _) _) _ = _
    rw [rest, Gamma.realLiteral_one]
    have rearrange : ∀ scale logPoint logGamma power gammas : Carrier,
        add (sub (mul (sub scale one) logPoint) logGamma) (sub power gammas) =
          sub (add (mul (sub scale one) logPoint) power) (add logGamma gammas) := by
      intro scale logPoint logGamma power gammas
      real_grind
    exact rearrange _ _ _ _ _

/-- The log density's code is `powerSum` less `lgammaSum` plus the
concentration total's `lgamma`, at the lanes. -/
theorem logDensityValue_eval (concentration : ChurchValue environment (.tensor [dimension + 1] .positive))
    (pure : Pure (logDensityValue concentration.value))
    (point : Shape.Index [dimension + 1] → base.positive) (input : Env base context) :
    (logDensityValue concentration.value).eval base pure (point, input) =
      add (sub (powerSum (dimension + 1) (lanes (concentration.eval input)) (lanes point))
          (lgammaSum (dimension + 1) (lanes (concentration.eval input))))
        (Analysis.lgamma (additiveLaws.finSum (dimension + 1) (lanes (concentration.eval input)))) := by
  have read : ∀ pure, Phrase.eval base (Phrase.weaken (Weights dimension) concentration.value) pure
      (point, input) = concentration.eval input :=
    fun _ => concentration.weaken_eval (.tensor [dimension + 1] .positive) point input
  have weakenedPure : Pure (concentration.value.weaken (Weights dimension)) :=
    (Weakened concentration).evidence.pure
  show add ((logWeight _ _ dimension id).eval base (Pure.left pure) (point, input))
      (Analysis.lgamma ((total _ dimension id).eval base (Pure.right pure) (point, input)).val) = _
  rw [logWeight_eval (context := Weights dimension :: context) (point, input) weakenedPure rfl
      dimension id (Pure.left pure),
    total_eval weakenedPure (point, input) dimension id]
  simp only [read]
  rfl

/-- The density's code is Problib's Dirichlet density at the lanes, at every
positive tensor. -/
theorem density_eval (concentration : ChurchValue environment (.tensor [dimension + 1] .positive))
    (point : Shape.Index [dimension + 1] → base.positive) (input : Env base context) :
    ENNReal.finite ((density concentration).eval (point, input)) =
      tensorDensity (concentration.eval input) point := by
  show ENNReal.finite (base.positiveToNNReal (base.expPositive
    ((logDensityValue concentration.value).eval base (logDensityValue_measurable concentration).choose
      (point, input)))) = _
  rw [Gamma.finite_expWeight, logDensityValue_eval]
  unfold tensorDensity
  rw [density_eq (concentration := lanes (concentration.eval input)) (point := lanes point)
    (fun index => (concentration.eval input (index, ())).property)
    (total_positive (concentration.eval input)) (fun index => (point (index, ())).property)]

/-- A call's density as Church code: `densityValue` at the call's
concentration. -/
@[church, macro_inline, trust_claim]
def dirichletCallRealizer {concentration : context ⊢ ℝ>0^[dimension + 1]}
    {evidence : ValueEvidence environment (.tensor [dimension + 1] .positive) concentration}
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment (.tensor [dimension + 1] .positive) encode)
      (dirichletCallDensity evidence encode) :=
  densityCodeRealizer (density ⟨concentration, evidence⟩).toCode
    (fun pair => (density ⟨concentration, evidence⟩).eval (densityEncode encode pair))
    ((density ⟨concentration, evidence⟩).toCode_realizes fun _ => rfl)
    (fun parameter point => density_eval ⟨concentration, evidence⟩ point (encode parameter))

end Call

/-! ### The log density -/

/-- The log density as Church code over a point and a concentration, the point
at the head. -/
@[trust_claim] def dirichletLogDensity (dimension : Nat) :
    Val [Weights dimension, Weights dimension] .real :=
  logDensityValue (.var .head)

/-- The code is the logarithm of the Dirichlet density at every positive
tensor. -/
@[trust_claim] theorem dirichletLogDensity_realizes (pure : Pure (dirichletLogDensity dimension))
    (point concentration : Shape.Index [dimension + 1] → base.positive) :
    (dirichletLogDensity dimension).eval base pure (point, concentration, ()) =
      Analysis.Logarithm.logIntegral (ENNReal.toReal (tensorDensity concentration point)) := by
  unfold tensorDensity
  rw [density_eq (concentration := lanes concentration) (point := lanes point)
      (fun index => (concentration (index, ())).property) (total_positive concentration)
      (fun index => (point (index, ())).property),
    ENNReal.toReal_ofReal (Analysis.exp_positive _).1, Analysis.log_exp]
  exact logDensityValue_eval (environment := weightsEnvironment dimension)
    ⟨.var .head, ⟨rfl, ValueMeasurable.var _ _⟩⟩ pure point (concentration, ())

end RePPL.Distributions.Dirichlet
