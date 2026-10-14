import RePPL.Ag.Templates.SMC
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Jacobian
import Problib.Measure.Integral.Lebesgue.AlmostEverywhere

/-! # SMCP3 as a move between target programs

An SMCP3 move carries a population from a target `π` over `X` to a target `π'`
over `Y`. Each lane draws an auxiliary `u ~ K(x)`, maps `(x, u)` to `(y, v)` by
a transform `F`, keeps `y`, and multiplies its weight by

  w(x, u) = π'(y) L(v | y) / (π(x) K(u | x)).

`K`, `L` and `F` are Church code, and every factor of `w` is the exhibit of a
density answer: `π` and `π'` against their references, `K` and `L` against
theirs. `L` is a density and a law: the move never runs it.

The template asks two obligations of its caller beyond the four density
answers. `preserves` is the change of variables: `F` carries the product of the
references of `π` and `K` to the product of the references of `π'` and `L`. A
bijection whose Jacobian is one between Lebesgue references, or a bijection
between counting references, satisfies it. `support` says the numerator
vanishes where the denominator does, at almost every point of the source
references, so the quotient is the density ratio almost everywhere. A source
density with a null set of zeros, such as `Uniform` scored by its draw, meets
it.

`smcp3` is the move at one reference: both targets have a density against it,
and `forward` and `backward` (the paper's `K` and `L`) are programs over the
context whose densities are the unit against their own laws, so the caller
names `forward`, `backward`, `F` and the reference, and `derive` answers the
rest. Both default to the unit draw, for a map that needs no auxiliary
randomness. GenJAX's `change` and GenParticleFilters'
`pf_move_reweight!` with one proposal are this move.

A map that changes volume, such as `F(x, u) = (2x, u)` at Lebesgue references,
carries a Jacobian `J`, and the weight becomes `J(x, u) π'(y) L(v | y) / (π(x)
K(u | x))`. `smcp3JacobianMove` takes `J` as code beside `F`, and
`preserves` then asks `F` to carry the source references weighted by `J` to
the target references, so a wrong `J` leaves it false. The one-reference
`smcp3Jacobian` asks a Jacobian request about `F` instead, whose answer is the
code for `J` and that change of variables, and `derive` answers it for affine
maps. `smcp3_law` is the one proof behind both forms: `smcp3Move` is its case
`J = 1`.

`smcp3Move` concludes in `MoveAnswer π π'` through `propagate`: the lane
program is the weighted sampler `bind K (ret (F₁, w))`, and its sequential
equation is `smcp3_lintegral`. That sampler is the stage at `K`'s unit-weight
draws with `w` as a returned numerator (`smcp3_refines`), so `smcp3_law` is
`stageCode_law` with `smcp3_lintegral` as the stage equation.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Inference
open RePPL.Ag.Continuous
open Ch Ch.Semantics

/-! ### The measure-level equation -/

section Measure

variable {X U Y V : Type} {spaceX : Space X} {spaceU : Space U} {spaceY : Space Y}
  {spaceV : Space V}

/-- The SMCP3 sequential equation. The source is a density against `refX`, the
forward kernel a density against `refU`, the target a density against `refY`,
and the backward law a density against `refV` of unit mass. When `F` carries
`refX ⊗ refU`, weighted by the Jacobian `J`, to `refY ⊗ refV`, and the weight
balances the four densities and `J` at almost every point, the source bound
through the weighted forward kernel is the target. Almost every point is read
in turn: almost every `x` under `refX`, then almost every `u` under `refU x`.
The balance can fail where the source density vanishes and the target density
does not, so long as that set is null. `J` enters only under integrals it is
the factor of, so it needs no measurability of its own. -/
theorem smcp3_lintegral {source : Measure spaceX} {refX : Measure spaceX}
    {sourceDensity : X → ENNReal}
    (sourceDensityMeasurable : ENNRealMeasurable spaceX sourceDensity)
    (sourceIsDensity : source = refX.withDensity sourceDensity)
    {forward : Kernel spaceX spaceU} (forwardFinite : Kernel.IsSFinite forward)
    {refU : X → Measure spaceU} {forwardDensity : X → U → ENNReal}
    (forwardDensityMeasurable : ∀ x, ENNRealMeasurable spaceU (forwardDensity x))
    (forwardIsDensity : ∀ x, forward x = (refU x).withDensity (forwardDensity x))
    {target : Measure spaceY} {refY : Measure spaceY} {targetDensity : Y → ENNReal}
    (targetDensityMeasurable : ENNRealMeasurable spaceY targetDensity)
    (targetIsDensity : target = refY.withDensity targetDensity)
    {refV : Y → Measure spaceV} {backwardDensity : Y → V → ENNReal}
    (backwardDensityMeasurable : ENNRealMeasurable (Space.product spaceY spaceV)
      (fun pair => backwardDensity pair.1 pair.2))
    (backwardMass : ∀ y, lintegral (refV y) (backwardDensity y) = ENNReal.one)
    {transform : X × U → Y × V}
    (transformMeasurable : MeasurableMap (Space.product spaceX spaceU)
      (Space.product spaceY spaceV) transform)
    {weight : X × U → ENNReal}
    (weightMeasurable : ENNRealMeasurable (Space.product spaceX spaceU) weight)
    {jacobian : X × U → ENNReal}
    (balance : refX.AE fun x => (refU x).AE fun u =>
      ENNReal.mul (sourceDensity x) (ENNReal.mul (forwardDensity x u) (weight (x, u))) =
      ENNReal.mul (jacobian (x, u)) (ENNReal.mul (targetDensity (transform (x, u)).1)
        (backwardDensity (transform (x, u)).1 (transform (x, u)).2)))
    (preserves : ∀ function, ENNRealMeasurable (Space.product spaceY spaceV) function →
      lintegral refX (fun x => lintegral (refU x)
          (fun u => ENNReal.mul (jacobian (x, u)) (function (transform (x, u))))) =
        lintegral refY (fun y => lintegral (refV y) (fun v => function (y, v))))
    {function : Y → ENNReal} (functionMeasurable : ENNRealMeasurable spaceY function) :
    lintegral source (fun x => lintegral (forward x)
        (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      lintegral target function := by
  have integrandMeasurable : ENNRealMeasurable (Space.product spaceX spaceU)
      (fun pair => ENNReal.mul (weight pair) (function (transform pair).1)) :=
    ENNRealMeasurable.mul weightMeasurable (functionMeasurable.comp
      (MeasurableMap.comp (Space.first_measurable spaceY spaceV) transformMeasurable))
  have sectionMeasurable : ∀ x, ENNRealMeasurable spaceU
      (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1)) := fun x =>
    integrandMeasurable.comp (Space.pair_measurable (MeasurableMap.constant spaceU spaceX x)
      (MeasurableMap.identity spaceU))
  have backwardSection : ∀ y, ENNRealMeasurable spaceV (backwardDensity y) := fun y =>
    backwardDensityMeasurable.comp (Space.pair_measurable
      (MeasurableMap.constant spaceV spaceY y) (MeasurableMap.identity spaceV))
  have jointMeasurable : ENNRealMeasurable (Space.product spaceY spaceV) (fun pair =>
      ENNReal.mul (ENNReal.mul (targetDensity pair.1) (backwardDensity pair.1 pair.2))
        (function pair.1)) :=
    ENNRealMeasurable.mul
      (ENNRealMeasurable.mul (targetDensityMeasurable.comp (Space.first_measurable _ _))
        backwardDensityMeasurable)
      (functionMeasurable.comp (Space.first_measurable _ _))
  rw [sourceIsDensity, lintegral_withDensity _ sourceDensityMeasurable
    (Kernel.lintegral_measurable_joint forward forwardFinite
      (function := fun x u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))
      integrandMeasurable)]
  have inner : refX.AEEq (fun x => ENNReal.mul (sourceDensity x) (lintegral (forward x)
      (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))))
      (fun x => lintegral (refU x) (fun u => ENNReal.mul (jacobian (x, u)) (ENNReal.mul
        (ENNReal.mul (targetDensity (transform (x, u)).1)
          (backwardDensity (transform (x, u)).1 (transform (x, u)).2))
        (function (transform (x, u)).1)))) := by
    refine Measure.AE.mono balance fun x balanced => ?_
    show ENNReal.mul (sourceDensity x) (lintegral (forward x)
      (fun u => ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) = _
    rw [forwardIsDensity x, lintegral_withDensity _ (forwardDensityMeasurable x)
      (sectionMeasurable x), ← lintegral_smul _ _
        (ENNRealMeasurable.mul (forwardDensityMeasurable x) (sectionMeasurable x))]
    apply lintegral_congr_ae
    refine Measure.AE.mono balanced fun u balancedAt => ?_
    show ENNReal.mul (sourceDensity x) (ENNReal.mul (forwardDensity x u)
      (ENNReal.mul (weight (x, u)) (function (transform (x, u)).1))) =
      ENNReal.mul (jacobian (x, u)) (ENNReal.mul
        (ENNReal.mul (targetDensity (transform (x, u)).1)
          (backwardDensity (transform (x, u)).1 (transform (x, u)).2))
        (function (transform (x, u)).1))
    rw [← ENNReal.mul_assoc (forwardDensity x u), ← ENNReal.mul_assoc (sourceDensity x),
      balancedAt, ENNReal.mul_assoc (jacobian (x, u))]
  rw [lintegral_congr_ae inner, preserves _ jointMeasurable, targetIsDensity,
    lintegral_withDensity _ targetDensityMeasurable functionMeasurable]
  apply lintegral_congr
  intro y
  have reorder : ∀ v, ENNReal.mul (ENNReal.mul (targetDensity y) (backwardDensity y v))
      (function y) = ENNReal.mul (ENNReal.mul (targetDensity y) (function y))
        (backwardDensity y v) := by
    intro v
    rw [ENNReal.mul_assoc, ENNReal.mul_comm (backwardDensity y v), ← ENNReal.mul_assoc]
  rw [lintegral_congr _ reorder, lintegral_smul _ _ (backwardSection y), backwardMass y,
    ENNReal.mul_one]

end Measure

/-! ### Church values under substitution -/

section Values

variable {source target : Ctx} {sourceEnvironment : FirstOrderContext source}
  {targetEnvironment : FirstOrderContext target} {ty : Ty} {result : FirstOrder ty}

/-- A delivered value read through a measurable substitution. -/
def substValue (delivered : ChurchValue sourceEnvironment result)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution) :
    ChurchValue targetEnvironment result where
  value := delivered.value.subst substitution
  evidence := ⟨_, ValueMeasurable.subst delivered.evidence.measurable substitution
    (fun boundVar => measurable.pure boundVar) (fun boundVar => measurable.measurable boundVar)⟩

theorem substValue_eval (delivered : ChurchValue sourceEnvironment result)
    (substitution : RePPL.Ch.Substitution source target)
    (measurable : MeasurableSubstitution sourceEnvironment targetEnvironment substitution)
    (input : Env base target) :
    (substValue delivered substitution measurable).eval input =
      delivered.eval (substitution.eval base (fun boundVar => measurable.pure boundVar) input) :=
  eval_subst_pure _ _ _ _ input

variable {context : Ctx} {environment : FirstOrderContext context}

/-- The quotient of two delivered nonnegative values, through the reals: the
clamp of the real quotient, which is zero where the denominator is. -/
def quotientValue (numerator denominator : ChurchValue environment .nnreal) :
    ChurchValue environment .nnreal where
  value := ch% toNNReal (numerator.value / denominator.value)
  evidence := ⟨_, ValueMeasurable.toNNReal (ValueMeasurable.realDiv
    (ValueMeasurable.nnrealToReal numerator.evidence.measurable)
    (ValueMeasurable.nnrealToReal denominator.evidence.measurable))⟩

theorem quotientValue_eval (numerator denominator : ChurchValue environment .nnreal)
    (input : Env base context) :
    (quotientValue numerator denominator).eval input =
      NNReal.ofReal (div (numerator.eval input).toReal (denominator.eval input).toReal) :=
  rfl

/-- The quotient times its denominator is its numerator where the denominator
is positive, and wherever the numerator vanishes with it. -/
theorem quotientValue_balance (numerator denominator : ChurchValue environment .nnreal)
    (input : Env base context)
    (support : denominator.eval input = NNReal.zero → numerator.eval input = NNReal.zero) :
    ENNReal.mul (.finite (denominator.eval input))
        (.finite ((quotientValue numerator denominator).eval input)) =
      .finite (numerator.eval input) := by
  rw [quotientValue_eval, ENNReal.finite_mul_finite]
  by_cases zero : denominator.eval input = NNReal.zero
  · rw [support zero, zero, NNReal.zero_mul]
  · have quotient : NNReal.ofReal (div (numerator.eval input).toReal
        (denominator.eval input).toReal) = NNReal.div (numerator.eval input)
          (denominator.eval input) := by
      apply NNReal.ext
      rw [NNReal.toReal_div]
      exact NNReal.toReal_ofReal (div_nonnegative (numerator.eval input).property
        (denominator.eval input).property)
    rw [quotient, NNReal.mul_div_cancel _ zero]

end Values

/-! ### The weight as Church code -/

section Weight

variable {context : Ctx} (environment : FirstOrderContext context)
  {current next auxiliary reverse : Ty} (currentType : FirstOrder current)
  (nextType : FirstOrder next) (auxiliaryType : FirstOrder auxiliary)
  (reverseType : FirstOrder reverse)

/-- Read a program over the new value at the transformed point: the new value
is the transform's first component. -/
def nextSubstitution (transform : (context, current, auxiliary) ⊢ next × reverse) :
    RePPL.Ch.Substitution (next :: context) (auxiliary :: current :: context)
  | _, .head => .fst transform
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- Read a program over the new value and the backward auxiliary at the
transformed point. -/
def backwardSubstitution (transform : (context, current, auxiliary) ⊢ next × reverse) :
    RePPL.Ch.Substitution (reverse :: next :: context) (auxiliary :: current :: context)
  | _, .head => .snd transform
  | _, .tail .head => .fst transform
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

theorem nextSubstitution_measurable
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType)) :
    MeasurableSubstitution (FirstOrderContext.cons nextType environment)
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (nextSubstitution transform.value) where
  pure := fun boundVar => by
    cases boundVar with
    | head =>
        exact (Bool.and_eq_true _ _).mpr ⟨nextType.total,
          (Bool.and_eq_true _ _).mpr ⟨reverseType.total, transform.evidence.pure⟩⟩
    | tail boundVar => exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    cases boundVar with
    | head => exact ValueMeasurable.fst (rightType := reverseType) transform.evidence.measurable
    | tail boundVar =>
        exact ValueMeasurable.var (FirstOrderContext.cons auxiliaryType
          (FirstOrderContext.cons currentType environment)) (.tail (.tail boundVar))

theorem backwardSubstitution_measurable
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType)) :
    MeasurableSubstitution (FirstOrderContext.cons reverseType
        (FirstOrderContext.cons nextType environment))
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (backwardSubstitution transform.value) where
  pure := fun boundVar => by
    rcases boundVar with _ | _ | boundVar
    · exact (Bool.and_eq_true _ _).mpr ⟨nextType.total,
        (Bool.and_eq_true _ _).mpr ⟨reverseType.total, transform.evidence.pure⟩⟩
    · exact (Bool.and_eq_true _ _).mpr ⟨nextType.total,
        (Bool.and_eq_true _ _).mpr ⟨reverseType.total, transform.evidence.pure⟩⟩
    · exact (environment.lookup boundVar).total
  measurable := fun boundVar => by
    rcases boundVar with _ | _ | boundVar
    · exact ValueMeasurable.snd (leftType := nextType) transform.evidence.measurable
    · exact ValueMeasurable.fst (rightType := reverseType) transform.evidence.measurable
    · exact ValueMeasurable.var (FirstOrderContext.cons auxiliaryType
        (FirstOrderContext.cons currentType environment)) (.tail (.tail boundVar))

theorem nextSubstitution_eval
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (images : ∀ {ty : Ty} (boundVar : Var (next :: context) ty),
      Pure (nextSubstitution transform.value boundVar)) :
    RePPL.Ch.Substitution.eval base (nextSubstitution transform.value) images
        (auxiliaryValue, value, input) =
      ((transform.eval (auxiliaryValue, value, input)).1, input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  cases boundVar <;> rfl

theorem backwardSubstitution_eval
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (images : ∀ {ty : Ty} (boundVar : Var (reverse :: next :: context) ty),
      Pure (backwardSubstitution transform.value boundVar)) :
    RePPL.Ch.Substitution.eval base (backwardSubstitution transform.value) images
        (auxiliaryValue, value, input) =
      ((transform.eval (auxiliaryValue, value, input)).2,
        (transform.eval (auxiliaryValue, value, input)).1, input) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Substitution.eval, Var.get_tabulate]
  rcases boundVar with _ | _ | boundVar <;> rfl

/-- The weight's numerator: the next target's density at the new value, times
the backward density of the backward auxiliary. -/
def smcp3Numerator
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (backwardDensity : ChurchValue (FirstOrderContext.cons reverseType
      (FirstOrderContext.cons nextType environment)) .nnreal)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType)) :
    ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal :=
  (substValue secondDensity (nextSubstitution transform.value)
      (nextSubstitution_measurable environment currentType nextType auxiliaryType
        reverseType transform)).mul
    (substValue backwardDensity (backwardSubstitution transform.value)
      (backwardSubstitution_measurable environment currentType nextType auxiliaryType
        reverseType transform))

/-- The weight's denominator: the current target's density at the lane's value,
times the forward density of the forward auxiliary. -/
def smcp3Denominator
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (forwardDensity : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal) :
    ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal :=
  (firstDensity.weaken auxiliaryType).mul forwardDensity

/-- The SMCP3 weight `π'(y) L(v | y) / (π(x) K(u | x))` at `(y, v) = F(x, u)`. -/
def smcp3Weight
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (forwardDensity : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (backwardDensity : ChurchValue (FirstOrderContext.cons reverseType
      (FirstOrderContext.cons nextType environment)) .nnreal)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType)) :
    ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal :=
  quotientValue (smcp3Numerator environment currentType nextType auxiliaryType reverseType
      secondDensity backwardDensity transform)
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity)

theorem smcp3Numerator_eval
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (backwardDensity : ChurchValue (FirstOrderContext.cons reverseType
      (FirstOrderContext.cons nextType environment)) .nnreal)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context) :
    (smcp3Numerator environment currentType nextType auxiliaryType reverseType secondDensity
        backwardDensity transform).eval (auxiliaryValue, value, input) =
      NNReal.mul (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input))
        (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
          (transform.eval (auxiliaryValue, value, input)).1, input)) := by
  rw [smcp3Numerator, ChurchValue.mul_eval, substValue_eval, substValue_eval,
    nextSubstitution_eval environment currentType nextType auxiliaryType reverseType,
    backwardSubstitution_eval environment currentType nextType auxiliaryType reverseType]

theorem smcp3Denominator_eval
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (forwardDensity : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context) :
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity).eval
        (auxiliaryValue, value, input) =
      NNReal.mul (firstDensity.eval (value, input))
        (forwardDensity.eval (auxiliaryValue, value, input)) := by
  rw [smcp3Denominator, ChurchValue.mul_eval, ChurchValue.weaken_eval]

/-- The weight balances the four densities wherever the numerator vanishes with
the denominator. -/
theorem smcp3Weight_balance
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (forwardDensity : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (backwardDensity : ChurchValue (FirstOrderContext.cons reverseType
      (FirstOrderContext.cons nextType environment)) .nnreal)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (support : NNReal.mul (firstDensity.eval (value, input))
        (forwardDensity.eval (auxiliaryValue, value, input)) = NNReal.zero →
      NNReal.mul (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1, input))
        (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
          (transform.eval (auxiliaryValue, value, input)).1, input)) = NNReal.zero) :
    ENNReal.mul (.finite (firstDensity.eval (value, input)))
        (ENNReal.mul (.finite (forwardDensity.eval (auxiliaryValue, value, input)))
          (.finite ((smcp3Weight environment currentType nextType auxiliaryType reverseType
            firstDensity secondDensity forwardDensity backwardDensity transform).eval
              (auxiliaryValue, value, input)))) =
      ENNReal.mul (.finite (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1,
          input)))
        (.finite (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
          (transform.eval (auxiliaryValue, value, input)).1, input))) := by
  rw [← ENNReal.mul_assoc, ENNReal.finite_mul_finite, ENNReal.finite_mul_finite,
    ENNReal.finite_mul_finite,
    ← smcp3Denominator_eval environment currentType auxiliaryType,
    ← smcp3Numerator_eval environment currentType nextType auxiliaryType reverseType]
  apply quotientValue_balance
  rw [smcp3Denominator_eval, smcp3Numerator_eval]
  exact support

/-- The SMCP3 weight for a map with a Jacobian,
`J(x, u) π'(y) L(v | y) / (π(x) K(u | x))` at `(y, v) = F(x, u)`. -/
def smcp3JacobianWeight
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (forwardDensity : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (backwardDensity : ChurchValue (FirstOrderContext.cons reverseType
      (FirstOrderContext.cons nextType environment)) .nnreal)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (jacobian : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal) :
    ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal :=
  quotientValue (jacobian.mul (smcp3Numerator environment currentType nextType auxiliaryType
      reverseType secondDensity backwardDensity transform))
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity)

/-- The weight with a Jacobian balances the four densities and the Jacobian
wherever the numerator vanishes with the denominator. -/
theorem smcp3JacobianWeight_balance
    (firstDensity : ChurchValue (FirstOrderContext.cons currentType environment) .nnreal)
    (secondDensity : ChurchValue (FirstOrderContext.cons nextType environment) .nnreal)
    (forwardDensity : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (backwardDensity : ChurchValue (FirstOrderContext.cons reverseType
      (FirstOrderContext.cons nextType environment)) .nnreal)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (jacobian : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (auxiliaryValue : auxiliary.denote base) (value : current.denote base)
    (input : Env base context)
    (support : NNReal.mul (firstDensity.eval (value, input))
        (forwardDensity.eval (auxiliaryValue, value, input)) = NNReal.zero →
      NNReal.mul (jacobian.eval (auxiliaryValue, value, input))
        (NNReal.mul (secondDensity.eval ((transform.eval (auxiliaryValue, value, input)).1,
          input))
        (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
          (transform.eval (auxiliaryValue, value, input)).1, input))) = NNReal.zero) :
    ENNReal.mul (.finite (firstDensity.eval (value, input)))
        (ENNReal.mul (.finite (forwardDensity.eval (auxiliaryValue, value, input)))
          (.finite ((smcp3JacobianWeight environment currentType nextType auxiliaryType
            reverseType firstDensity secondDensity forwardDensity backwardDensity transform
              jacobian).eval (auxiliaryValue, value, input)))) =
      ENNReal.mul (.finite (jacobian.eval (auxiliaryValue, value, input)))
        (ENNReal.mul (.finite (secondDensity.eval
            ((transform.eval (auxiliaryValue, value, input)).1, input)))
          (.finite (backwardDensity.eval ((transform.eval (auxiliaryValue, value, input)).2,
            (transform.eval (auxiliaryValue, value, input)).1, input)))) := by
  have balanced := quotientValue_balance (jacobian.mul (smcp3Numerator environment currentType
      nextType auxiliaryType reverseType secondDensity backwardDensity transform))
    (smcp3Denominator environment currentType auxiliaryType firstDensity forwardDensity)
    (auxiliaryValue, value, input) (by
      rw [smcp3Denominator_eval, ChurchValue.mul_eval, smcp3Numerator_eval]
      exact support)
  rw [smcp3Denominator_eval, ChurchValue.mul_eval, smcp3Numerator_eval] at balanced
  rw [← ENNReal.mul_assoc (.finite (firstDensity.eval (value, input)))]
  simp only [ENNReal.finite_mul_finite]
  exact balanced

end Weight

/-! ### The weighted sampler -/

section Sampler

variable {context : Ctx} (environment : FirstOrderContext context)
  {current next auxiliary reverse : Ty} (currentType : FirstOrder current)
  (nextType : FirstOrder next) (auxiliaryType : FirstOrder auxiliary)
  (reverseType : FirstOrder reverse)

/-- The SMCP3 lane step: draw the forward auxiliary, then return the transform's
new value with the weight. -/
def smcp3Sampler (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (weight : (context, current, auxiliary) ⊢ ℝ≥0) :
    (context, current) ⊢ Prob (next × ℝ≥0) :=
  .bind forward (.ret (.pair (.fst transform) weight))

/-- The SMCP3 lane sampler is the stage at the forward kernel's unit-weight
draws, with the weight as a returned numerator and the transform's new value as
the transform. -/
theorem smcp3_refines (forward : (context, current) ⊢ Prob auxiliary)
    (transform : (context, current, auxiliary) ⊢ next × reverse)
    (weight : (context, current, auxiliary) ⊢ ℝ≥0) :
    Phrase.Refines (stageCode (.bind forward (.ret Code.unitDraw)) (.ret weight) (.fst transform))
      (smcp3Sampler forward transform weight) :=
  stageCode_value_refines forward weight (.fst transform)

end Sampler

/-! ### The move -/

section Move

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {current next auxiliary reverse : Ty} {currentType : FirstOrder current}
  {nextType : FirstOrder next} {auxiliaryType : FirstOrder auxiliary}
  {reverseType : FirstOrder reverse} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode} {count : Nat} [NeZero count]
  {encoding : Encoding source environment}

/-- The law every SMCP3 move proves. A weight that balances the four densities
and a Jacobian `J` at almost every source point, with `F` carrying the source
references weighted by `J` to the target references, makes the lane sampler
carry the current target to the next. `J` is a plain function of the
parameter, the lane's value and the auxiliary: it enters only through the
balance and `preserves`, so the sampler never computes it unless the weight
does. -/
theorem smcp3_law {first : context ⊢ Measure current}
    {second : context ⊢ Measure next} {forward : (context, current) ⊢ Prob auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : Kernel source currentType.space}
    {secondReference : Kernel source nextType.space}
    {forwardReference : Kernel (Space.product source currentType.space) auxiliaryType.space}
    {backwardReference : Kernel (Space.product source nextType.space) reverseType.space}
    (firstMeaning : Nonempty (Interpretation environment currentType first))
    (secondMeaning : Nonempty (Interpretation environment nextType second))
    (forwardMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward))
    (backwardMeaning : Nonempty (Interpretation (FirstOrderContext.cons nextType environment)
      reverseType backward))
    (firstDensity : ChurchDensityAnswer source environment currentType encode measurable .sfin
      first firstReference)
    (secondDensity : ChurchDensityAnswer source environment nextType encode measurable .sfin
      second secondReference)
    (forwardDensity : ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) auxiliaryType (extendEncode encode)
      (extendEncode_measurable currentType measurable) .prob forward forwardReference)
    (backwardDensity : ChurchDensityAnswer (Space.product source nextType.space)
      (FirstOrderContext.cons nextType environment) reverseType (extendEncode encode)
      (extendEncode_measurable nextType measurable) .prob backward backwardReference)
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (weight : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (jacobian : α → current.denote base × auxiliary.denote base → ENNReal)
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
      lintegral (firstReference parameter) (fun value =>
          lintegral (forwardReference (parameter, value)) (fun auxiliaryValue =>
            ENNReal.mul (jacobian parameter (value, auxiliaryValue))
              (function (transform.eval (auxiliaryValue, value, encode parameter))))) =
        lintegral (secondReference parameter) (fun nextValue =>
          lintegral (backwardReference (parameter, nextValue)) (fun reverseValue =>
            function (nextValue, reverseValue))))
    (balance : ∀ parameter, (firstReference parameter).AE fun value =>
      (forwardReference (parameter, value)).AE fun auxiliaryValue =>
        ENNReal.mul (.finite (firstDensity.exhibit.eval (value, encode parameter)))
            (ENNReal.mul (.finite (forwardDensity.exhibit.eval
                (auxiliaryValue, value, encode parameter)))
              (.finite (weight.eval (auxiliaryValue, value, encode parameter)))) =
          ENNReal.mul (jacobian parameter (value, auxiliaryValue))
            (ENNReal.mul (.finite (secondDensity.exhibit.eval
                ((transform.eval (auxiliaryValue, value, encode parameter)).1, encode parameter)))
              (.finite (backwardDensity.exhibit.eval
                ((transform.eval (auxiliaryValue, value, encode parameter)).2,
                  (transform.eval (auxiliaryValue, value, encode parameter)).1,
                  encode parameter))))) :
    ∃ samplerMeaning : Interpretation (FirstOrderContext.cons currentType environment)
        (.product nextType .nnreal) (smcp3Sampler forward transform.value weight.value),
      ∀ parameter, ((law_meaning firstDensity).kernel (encode parameter)).bind
          (barycenterKernel (sectionAt ⟦samplerMeaning⟧ (encode parameter))) =
        (law_meaning secondDensity).kernel (encode parameter) := by
  obtain ⟨firstMeaning⟩ := firstMeaning
  obtain ⟨secondMeaning⟩ := secondMeaning
  have firstKernel : (law_meaning firstDensity).kernel = ⟦firstMeaning⟧ :=
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation firstMeaning
  have secondKernel : (law_meaning secondDensity).kernel = ⟦secondMeaning⟧ :=
    HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation secondMeaning
  rw [firstKernel, secondKernel]
  obtain ⟨forwardMeaning⟩ := forwardMeaning
  obtain ⟨backwardMeaning⟩ := backwardMeaning
  obtain ⟨firstWitness, ⟨firstMeasurable, firstIsDensity⟩, firstRealizes⟩ :=
    law_holds firstDensity firstMeaning
  obtain ⟨secondWitness, ⟨secondMeasurable, secondIsDensity⟩, secondRealizes⟩ :=
    law_holds secondDensity secondMeaning
  obtain ⟨forwardWitness, ⟨forwardMeasurable, forwardIsDensity⟩, forwardRealizes⟩ :=
    law_holds forwardDensity forwardMeaning
  obtain ⟨backwardWitness, ⟨backwardMeasurable, backwardIsDensity⟩, backwardRealizes⟩ :=
    law_holds backwardDensity backwardMeaning
  suffices facts : LaneStageFacts environment currentType auxiliaryType nextType encode
      (fun parameter => ⟦firstMeaning⟧ (encode parameter))
      (fun parameter => ⟦secondMeaning⟧ (encode parameter))
      (.bind forward (.ret Code.unitDraw)) (.ret weight.value) (.fst transform.value) from
    stageCode_law (smcp3_refines forward transform.value weight.value) facts
  refine ⟨Interpretation.unitStep (FirstOrderContext.cons currentType environment) auxiliaryType
      forwardMeaning,
    Interpretation.ret weight.value weight.evidence.measurable, _,
    ValueMeasurable.fst (leftType := nextType) (rightType := reverseType)
      transform.evidence.measurable,
    fun parameter value auxiliaryValue =>
      ENNReal.finite (weight.eval (auxiliaryValue, value, encode parameter)),
    fun parameter value => value_unbiased (FirstOrderContext.cons currentType environment)
      auxiliaryType weight (value, encode parameter),
    fun parameter function functionMeasurable => ?_⟩
  refine (lintegral_congr _ fun value => congrArg (fun measure => lintegral measure _)
    (unitStep_barycenter forwardMeaning (value, encode parameter))).trans ?_
  have sourceIsDensity := firstIsDensity parameter
  have targetIsDensity := secondIsDensity parameter
  rw [Kernel.precomp_apply] at sourceIsDensity targetIsDensity
  have backwardMass : ∀ nextValue, lintegral (backwardReference (parameter, nextValue))
      (backwardWitness (parameter, nextValue)) = ENNReal.one := by
    intro nextValue
    have probability := backwardMeaning.probability (extendEncode encode (parameter, nextValue))
    have density := backwardIsDensity (parameter, nextValue)
    rw [Kernel.precomp_apply] at density
    have sectionMeasurable : ENNRealMeasurable reverseType.space
        (backwardWitness (parameter, nextValue)) :=
      backwardMeasurable.comp (Space.pair_measurable
        (MeasurableMap.constant _ _ (parameter, nextValue)) (MeasurableMap.identity _))
    calc lintegral (backwardReference (parameter, nextValue))
          (backwardWitness (parameter, nextValue)) =
        lintegral (backwardReference (parameter, nextValue)) (fun reverseValue =>
          ENNReal.mul (backwardWitness (parameter, nextValue) reverseValue) ENNReal.one) :=
          lintegral_congr _ fun _ => (ENNReal.mul_one _).symm
      _ = lintegral ((backwardReference (parameter, nextValue)).withDensity
          (backwardWitness (parameter, nextValue))) (fun _ => ENNReal.one) :=
          (lintegral_withDensity _ sectionMeasurable (ENNRealMeasurable.constant _ _)).symm
      _ = ENNReal.one := by
          rw [lintegral_const, ENNReal.one_mul, ← density]
          exact probability.univ_eq_one
  exact smcp3_lintegral (source := ⟦firstMeaning⟧ (encode parameter))
    (forward := sectionAt ⟦forwardMeaning⟧ (encode parameter))
    (refU := fun value => forwardReference (parameter, value))
    (forwardDensity := fun value => forwardWitness (parameter, value))
    (refV := fun nextValue => backwardReference (parameter, nextValue))
    (backwardDensity := fun nextValue => backwardWitness (parameter, nextValue))
    (weight := fun pair => ENNReal.finite (weight.eval (pair.2, pair.1, encode parameter)))
    (jacobian := jacobian parameter)
    (firstMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
      (MeasurableMap.identity _)))
    sourceIsDensity
    (sectionAtFinite forwardMeaning.meaning.sfinite (encode parameter))
    (fun value => forwardMeasurable.comp (Space.pair_measurable
      (MeasurableMap.constant _ _ (parameter, value)) (MeasurableMap.identity _)))
    (fun value => by
      rw [sectionAt_extend currentType measurable]
      exact forwardIsDensity (parameter, value))
    (secondMeasurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ parameter)
      (MeasurableMap.identity _)))
    targetIsDensity
    (backwardMeasurable.comp (Space.pair_measurable (Space.pair_measurable
      (MeasurableMap.constant _ _ parameter) (Space.first_measurable _ _))
      (Space.second_measurable _ _)))
    backwardMass
    (transformAt_measurable environment currentType nextType auxiliaryType reverseType
      transform (encode parameter))
    ((ValueMeasurable.weight weight.evidence.measurable).comp
      (Space.pair_measurable (Space.second_measurable _ _) (Space.pair_measurable
        (Space.first_measurable _ _) (MeasurableMap.constant _ environment.space
          (encode parameter)))))
    (Measure.AE.mono (balance parameter) fun value balanced =>
      Measure.AE.mono balanced fun auxiliaryValue balancedAt => by
        dsimp only
        rw [← firstRealizes parameter value,
          ← forwardRealizes (parameter, value) auxiliaryValue,
          ← secondRealizes parameter, ← backwardRealizes (parameter, _)]
        exact balancedAt)
    (fun function functionMeasurable => preserves parameter function functionMeasurable)
    functionMeasurable

/-- `smcp3`: move every lane by the forward kernel and the transform, and
multiply its weight by the ratio of the next target and backward densities to
the current target and forward densities. The four densities are answers about
the programs `π`, `π'`, `K` and `L`; the references they are stated against are
the caller's choice, and `preserves` ties them together through the transform.
`L` enters only through its density, so the move never runs it. -/
@[macro_inline] def smcp3Move {first : context ⊢ Measure current}
    {second : context ⊢ Measure next} {forward : (context, current) ⊢ Prob auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : Kernel source currentType.space}
    {secondReference : Kernel source nextType.space}
    {forwardReference : Kernel (Space.product source currentType.space) auxiliaryType.space}
    {backwardReference : Kernel (Space.product source nextType.space) reverseType.space}
    (firstMeaning : Nonempty (Interpretation environment currentType first))
    (secondMeaning : Nonempty (Interpretation environment nextType second))
    (forwardMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward))
    (backwardMeaning : Nonempty (Interpretation (FirstOrderContext.cons nextType environment)
      reverseType backward))
    (firstDensity : Encoded.ChurchDensityAnswer source environment currentType .sfin
      first firstReference encoding)
    (secondDensity : Encoded.ChurchDensityAnswer source environment nextType .sfin
      second secondReference encoding)
    (forwardDensity : Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) auxiliaryType .prob forward forwardReference
        (Encoding.extend currentType (inner := encoding)))
    (backwardDensity : Encoded.ChurchDensityAnswer (Space.product source nextType.space)
      (FirstOrderContext.cons nextType environment) reverseType .prob backward backwardReference
        (Encoding.extend nextType (inner := encoding)))
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
      lintegral (firstReference parameter) (fun value =>
          lintegral (forwardReference (parameter, value)) (fun auxiliaryValue =>
            function (transform.eval (auxiliaryValue, value, encoding.encode parameter)))) =
        lintegral (secondReference parameter) (fun nextValue =>
          lintegral (backwardReference (parameter, nextValue)) (fun reverseValue =>
            function (nextValue, reverseValue))))
    (support : ∀ parameter, (firstReference parameter).AE fun value =>
      (forwardReference (parameter, value)).AE fun auxiliaryValue =>
        NNReal.mul (firstDensity.exhibit.eval (value, encoding.encode parameter))
            (forwardDensity.exhibit.eval (auxiliaryValue, value, encoding.encode parameter)) =
            NNReal.zero →
          NNReal.mul (secondDensity.exhibit.eval
              ((transform.eval (auxiliaryValue, value, encoding.encode parameter)).1,
                encoding.encode parameter))
            (backwardDensity.exhibit.eval
              ((transform.eval (auxiliaryValue, value, encoding.encode parameter)).2,
                (transform.eval (auxiliaryValue, value, encoding.encode parameter)).1,
                  encoding.encode parameter)) =
            NNReal.zero) :
    Encoded.MoveAnswer source environment currentType nextType count first second encoding :=
  let weight := smcp3Weight environment currentType nextType auxiliaryType reverseType
    firstDensity.exhibit secondDensity.exhibit forwardDensity.exhibit backwardDensity.exhibit
    transform
  propagate
    (ledger := ((firstDensity.ledger.append secondDensity.ledger).append
      forwardDensity.ledger).append backwardDensity.ledger)
    (smcp3Sampler forward transform.value weight.value)
    (law_meaning firstDensity) (law_meaning secondDensity)
    (smcp3_law firstMeaning secondMeaning forwardMeaning backwardMeaning firstDensity
      secondDensity forwardDensity backwardDensity transform weight
      (fun _ _ => ENNReal.one)
      (fun parameter function functionMeasurable => by
        rw [← preserves parameter function functionMeasurable]
        exact lintegral_congr _ fun _ => lintegral_congr _ fun _ => ENNReal.one_mul _)
      (fun parameter => Measure.AE.mono (support parameter) fun value supported =>
        Measure.AE.mono supported fun auxiliaryValue supportedAt =>
          (smcp3Weight_balance environment currentType nextType auxiliaryType reverseType
            firstDensity.exhibit secondDensity.exhibit forwardDensity.exhibit
            backwardDensity.exhibit transform auxiliaryValue value (encoding.encode parameter)
            supportedAt).trans (ENNReal.one_mul _).symm))

/-- `smcp3` for a map with a Jacobian: the weight also multiplies by `J`, the
factor by which `F` changes the references. `preserves` asks `F` to carry the
source references weighted by `J` to the target references, the equation
`((ν ⊗ ρ).withDensity J).map F = ν' ⊗ ρ'` read through integrals, so a wrong
`J` leaves it false. `support` is `smcp3Move`'s. -/
@[macro_inline] def smcp3JacobianMove {first : context ⊢ Measure current}
    {second : context ⊢ Measure next} {forward : (context, current) ⊢ Prob auxiliary}
    {backward : (context, next) ⊢ Prob reverse}
    {firstReference : Kernel source currentType.space}
    {secondReference : Kernel source nextType.space}
    {forwardReference : Kernel (Space.product source currentType.space) auxiliaryType.space}
    {backwardReference : Kernel (Space.product source nextType.space) reverseType.space}
    (firstMeaning : Nonempty (Interpretation environment currentType first))
    (secondMeaning : Nonempty (Interpretation environment nextType second))
    (forwardMeaning : Nonempty (Interpretation (FirstOrderContext.cons currentType environment)
      auxiliaryType forward))
    (backwardMeaning : Nonempty (Interpretation (FirstOrderContext.cons nextType environment)
      reverseType backward))
    (firstDensity : Encoded.ChurchDensityAnswer source environment currentType .sfin
      first firstReference encoding)
    (secondDensity : Encoded.ChurchDensityAnswer source environment nextType .sfin
      second secondReference encoding)
    (forwardDensity : Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) auxiliaryType .prob forward forwardReference
        (Encoding.extend currentType (inner := encoding)))
    (backwardDensity : Encoded.ChurchDensityAnswer (Space.product source nextType.space)
      (FirstOrderContext.cons nextType environment) reverseType .prob backward backwardReference
        (Encoding.extend nextType (inner := encoding)))
    (transform : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product nextType reverseType))
    (jacobian : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
      lintegral (firstReference parameter) (fun value =>
          lintegral (forwardReference (parameter, value)) (fun auxiliaryValue =>
            ENNReal.mul (.finite (jacobian.eval (auxiliaryValue, value, encoding.encode parameter)))
              (function (transform.eval (auxiliaryValue, value, encoding.encode parameter))))) =
        lintegral (secondReference parameter) (fun nextValue =>
          lintegral (backwardReference (parameter, nextValue)) (fun reverseValue =>
            function (nextValue, reverseValue))))
    (support : ∀ parameter, (firstReference parameter).AE fun value =>
      (forwardReference (parameter, value)).AE fun auxiliaryValue =>
        NNReal.mul (firstDensity.exhibit.eval (value, encoding.encode parameter))
            (forwardDensity.exhibit.eval (auxiliaryValue, value, encoding.encode parameter)) =
            NNReal.zero →
          NNReal.mul (secondDensity.exhibit.eval
              ((transform.eval (auxiliaryValue, value, encoding.encode parameter)).1,
                encoding.encode parameter))
            (backwardDensity.exhibit.eval
              ((transform.eval (auxiliaryValue, value, encoding.encode parameter)).2,
                (transform.eval (auxiliaryValue, value, encoding.encode parameter)).1,
                  encoding.encode parameter)) =
            NNReal.zero) :
    Encoded.MoveAnswer source environment currentType nextType count first second encoding :=
  let weight := smcp3JacobianWeight environment currentType nextType auxiliaryType reverseType
    firstDensity.exhibit secondDensity.exhibit forwardDensity.exhibit backwardDensity.exhibit
    transform jacobian
  propagate
    (ledger := ((firstDensity.ledger.append secondDensity.ledger).append
      forwardDensity.ledger).append backwardDensity.ledger)
    (smcp3Sampler forward transform.value weight.value)
    (law_meaning firstDensity) (law_meaning secondDensity)
    (smcp3_law firstMeaning secondMeaning forwardMeaning backwardMeaning firstDensity
      secondDensity forwardDensity backwardDensity transform weight
      (fun parameter pair => .finite (jacobian.eval (pair.2, pair.1, encoding.encode parameter)))
      preserves
      (fun parameter => Measure.AE.mono (support parameter) fun value supported =>
        Measure.AE.mono supported fun auxiliaryValue supportedAt =>
          smcp3JacobianWeight_balance environment currentType nextType auxiliaryType
            reverseType firstDensity.exhibit secondDensity.exhibit forwardDensity.exhibit
            backwardDensity.exhibit transform jacobian auxiliaryValue value
              (encoding.encode parameter)
            fun zero => by rw [supportedAt zero]; exact NNReal.mul_zero _))

end Move

/-! ### Premises for moves with fixed-law proposals

A forward or backward program that does not read the lane's value is a program
over the context, weakened under one binder. `weakenedDensity` answers its
density premise with the unit density against its own law, held constant in the
bound value. With such references on both sides, the transform that swaps the
lane's value and the auxiliary preserves the references by Tonelli
(`swap_preserves`). -/

section Fixed

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {current : Ty} (currentType : FirstOrder current)
  {encoding : Encoding source environment}

/-- A kernel over the parameters, read at a parameter and a bound value by
ignoring the value. -/
noncomputable def constantReference {β : Type} {target : Space β}
    (reference : Kernel source target) :
    Kernel (Space.product source currentType.space) target :=
  reference.precomp Prod.fst (Space.first_measurable _ _)

/-- The unit density. -/
def unitDensity {ty : Ty} {result : FirstOrder ty} {bound : Ctx}
    (boundEnvironment : FirstOrderContext bound) :
    ChurchValue (FirstOrderContext.cons result boundEnvironment) .nnreal :=
  ⟨.nnrat 1, ⟨rfl, ValueMeasurable.nnrat _ 1⟩⟩

/-- A program weakened under the bound value has the unit density against its
own law, held constant in the bound value. -/
@[macro_inline] def weakenedDensity {ty : Ty} {result : FirstOrder ty}
    {program : context ⊢ Prob ty}
    (meaning : Nonempty (Interpretation environment result program)) :
    Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) result .prob
      (program.rename (Renaming.weaken current))
      (constantReference currentType
        (⟦chosen meaning⟧.precomp encoding.encode encoding.measurable))
        (Encoding.extend currentType (inner := encoding)) where
  exhibit := unitDensity (result := result) (FirstOrderContext.cons currentType environment)
  ledger := .nil
  holds := by
    refine law_holds_of ((chosen meaning).rename (FirstOrderContext.cons currentType environment)
        (Renaming.weaken current)) ⟨fun _ _ => ENNReal.finite (base.nnrealLiteral 1),
      ⟨ENNRealMeasurable.constant _ _, fun input => ?_⟩,
      fun _ _ => by simp only [ChurchValue.eval, unitDensity, Phrase.eval]⟩
    have one : ENNReal.finite (base.nnrealLiteral 1) = ENNReal.one :=
      congrArg ENNReal.finite NNReal.ofRat_one
    change _ = _
    rw [one]
    change _ = Measure.withDensity _ (fun _ => ENNReal.one)
    rw [Measure.withDensity_one, constantReference, Kernel.precomp_apply, Kernel.precomp_apply,
      Kernel.precomp_apply]
    exact (Interpretation.rename_apply _ _ _ _).trans
      (congrArg _ (Renaming.eval_weaken base input.2 (encoding.encode input.1)))
    exact Space.first_measurable _ _

variable {ty : Ty} (valueType : FirstOrder ty)

/-- The transform `(x, u) ↦ (u, x)`: the auxiliary becomes the new value and the
old value the backward auxiliary. -/
def swapTransform :
    ChurchValue (FirstOrderContext.cons valueType (FirstOrderContext.cons valueType environment))
      (.product valueType valueType) :=
  ⟨.pair (.var .head) (.var (.tail .head)), ⟨_, ValueMeasurable.pair
    (ValueMeasurable.var _ .head) (ValueMeasurable.var _ (.tail .head))⟩⟩

/-- The swap preserves the product of a program's law with itself, held
constant in the bound value. This is the `preserves` premise of `smcp3Move`
when all four references are that law. -/
theorem swap_preserves {grade : Grade} {program : Code context grade ty}
    (meaning : Nonempty (Interpretation environment valueType program)) (parameter : α)
    (function : ty.denote base × ty.denote base → ENNReal)
    (functionMeasurable : ENNRealMeasurable (Space.product valueType.space valueType.space)
      function) :
    lintegral ((⟦chosen meaning⟧.precomp encode measurable) parameter) (fun value =>
        lintegral (constantReference valueType (⟦chosen meaning⟧.precomp encode measurable)
            (parameter, value)) (fun auxiliaryValue =>
          function ((swapTransform (environment := environment) valueType).eval
            (auxiliaryValue, value, encode parameter)))) =
      lintegral ((⟦chosen meaning⟧.precomp encode measurable) parameter) (fun nextValue =>
        lintegral (constantReference valueType (⟦chosen meaning⟧.precomp encode measurable)
            (parameter, nextValue))
          (fun reverseValue => function (nextValue, reverseValue))) :=
  let finite := (chosen meaning).meaning.sfinite.precomp encode measurable
  lintegral_lintegral_swap _ _ (finite.measure parameter) (finite.measure parameter)
    (function := fun pair => function (pair.2, pair.1))
    (functionMeasurable.comp (Space.swap_measurable _ _))

/-- A positive literal is a nonzero density value. -/
theorem nnrealLiteral_ne_zero (value : Problib.Probability.NNRat) (positive : 0 < value.val) :
    base.nnrealLiteral value ≠ NNReal.zero := by
  intro zero
  have below := (NNReal.ofRat_lt_iff 0 value.val (by decide) value.nonnegative).mpr positive
  rw [NNReal.ofRat_zero] at below
  change NNReal.lt NNReal.zero (base.nnrealLiteral value) at below
  rw [zero] at below
  exact NNReal.lt_irrefl _ below

end Fixed

/-! ### One reference -/

section Preserving

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
  {current auxiliary reverse : Ty} {currentType : FirstOrder current}
  {count : Nat} [NeZero count]
  {encoding : Encoding source environment}

/-- `smcp3` at one reference: both targets have a density against `reference`,
and the programs `forward` and `backward` (the paper's `K` and `L`) do not
read the lane's value. Their densities are the unit against their own laws, so
the weight is `π'(F₁(x, u)) / π(x)`, and `preserves` asks `F` to carry
`reference ⊗ forward` to `reference ⊗ backward`. `support` asks it only where
the source density vanishes. `forward` and `backward` default to the unit
draw, which fixes their types at the call. Their carriers default to their
first-order evidence, which no unification with `f` could fill under
`cut_with`. -/
@[macro_inline] def smcp3 {first second : context ⊢ Measure current}
    (reference : Kernel source currentType.space)
    (forward : context ⊢ Prob auxiliary := by exact .ret .unit)
    (backward : context ⊢ Prob reverse := by exact .ret .unit)
    (auxiliaryType : FirstOrder auxiliary := by repeat constructor)
    (reverseType : FirstOrder reverse := by repeat constructor)
    (f : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product currentType reverseType))
    (firstMeaning : Nonempty (Interpretation environment currentType first))
    (secondMeaning : Nonempty (Interpretation environment currentType second))
    (firstDensity : Encoded.ChurchDensityAnswer source environment currentType .sfin
      first reference encoding)
    (secondDensity : Encoded.ChurchDensityAnswer source environment currentType .sfin
      second reference encoding)
    (forwardMeaning : Nonempty (Interpretation environment auxiliaryType forward))
    (backwardMeaning : Nonempty (Interpretation environment reverseType backward))
    (preserves : ∀ parameter function,
      ENNRealMeasurable (Space.product currentType.space reverseType.space) function →
      lintegral (reference parameter) (fun value =>
          lintegral (constantReference currentType
              (⟦chosen forwardMeaning⟧.precomp encoding.encode encoding.measurable)
                (parameter, value))
            (fun auxiliaryValue => function
              (f.eval (auxiliaryValue, value, encoding.encode parameter)))) =
        lintegral (reference parameter) (fun value =>
          lintegral (constantReference currentType
              (⟦chosen backwardMeaning⟧.precomp encoding.encode encoding.measurable)
                (parameter, value))
            (fun reverseValue => function (value, reverseValue))))
    (support : ∀ parameter, (reference parameter).AE fun value =>
      (constantReference currentType
        (⟦chosen forwardMeaning⟧.precomp encoding.encode encoding.measurable)
          (parameter, value)).AE fun auxiliaryValue =>
        firstDensity.exhibit.eval (value, encoding.encode parameter) = NNReal.zero →
          secondDensity.exhibit.eval
            ((f.eval (auxiliaryValue, value, encoding.encode parameter)).1,
              encoding.encode parameter) =
            NNReal.zero) :
    Encoded.MoveAnswer source environment currentType currentType count first second encoding :=
  smcp3Move firstMeaning secondMeaning
    ⟨(chosen forwardMeaning).rename (FirstOrderContext.cons currentType environment)
      (Renaming.weaken current)⟩
    ⟨(chosen backwardMeaning).rename (FirstOrderContext.cons currentType environment)
      (Renaming.weaken current)⟩
    firstDensity secondDensity (weakenedDensity currentType forwardMeaning)
    (weakenedDensity currentType backwardMeaning) f preserves
    (fun parameter => Measure.AE.mono (support parameter) fun _ supported =>
      Measure.AE.mono supported fun _ vanishes zero => by
        rcases NNReal.mul_eq_zero_iff.mp zero with source | unit
        · rw [vanishes source]
          exact NNReal.zero_mul _
        · simp only [ChurchValue.eval, weakenedDensity, unitDensity, Phrase.eval] at unit
          exact absurd unit (nnrealLiteral_ne_zero _ (by decide)))

/-- `smcp3` at one reference for a map with a Jacobian. The caller names `F`,
and `J` is the answer to a Jacobian request about `F`: code for the factor by
which `F` changes `reference ⊗ forward` into `reference ⊗ backward`, with the
change of variables that is `preserves`. `derive` answers it for affine maps of
the line at Lebesgue references and for pairs of them
(`RePPL/Ag/Continuous/Jacobian.lean`), and the weight is
`J(x, u) π'(F₁(x, u)) / π(x)`. `forward` and `backward` default to the unit
draw, as in `smcp3`. -/
@[macro_inline] def smcp3Jacobian {first second : context ⊢ Measure current}
    (reference : Kernel source currentType.space)
    (forward : context ⊢ Prob auxiliary := by exact .ret .unit)
    (backward : context ⊢ Prob reverse := by exact .ret .unit)
    (auxiliaryType : FirstOrder auxiliary := by repeat constructor)
    (reverseType : FirstOrder reverse := by repeat constructor)
    (f : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) (.product currentType reverseType))
    (firstMeaning : Nonempty (Interpretation environment currentType first))
    (secondMeaning : Nonempty (Interpretation environment currentType second))
    (firstDensity : Encoded.ChurchDensityAnswer source environment currentType .sfin
      first reference encoding)
    (secondDensity : Encoded.ChurchDensityAnswer source environment currentType .sfin
      second reference encoding)
    (forwardMeaning : Nonempty (Interpretation environment auxiliaryType forward))
    (backwardMeaning : Nonempty (Interpretation environment reverseType backward))
    (J : PairJacobianAnswer environment encoding.encode currentType auxiliaryType currentType
      reverseType
      f.value (fun parameter => reference parameter)
      (fun parameter => (⟦chosen forwardMeaning⟧.precomp encoding.encode encoding.measurable)
        parameter)
      (fun parameter => reference parameter)
      (fun parameter => (⟦chosen backwardMeaning⟧.precomp encoding.encode encoding.measurable)
        parameter))
    (support : ∀ parameter, (reference parameter).AE fun value =>
      (constantReference currentType
        (⟦chosen forwardMeaning⟧.precomp encoding.encode encoding.measurable)
          (parameter, value)).AE fun auxiliaryValue =>
        firstDensity.exhibit.eval (value, encoding.encode parameter) = NNReal.zero →
          secondDensity.exhibit.eval
            ((f.eval (auxiliaryValue, value, encoding.encode parameter)).1,
              encoding.encode parameter) =
            NNReal.zero) :
    Encoded.MoveAnswer source environment currentType currentType count first second encoding :=
  smcp3JacobianMove (encoding := encoding) firstMeaning secondMeaning
    ⟨(chosen forwardMeaning).rename (FirstOrderContext.cons currentType environment)
      (Renaming.weaken current)⟩
    ⟨(chosen backwardMeaning).rename (FirstOrderContext.cons currentType environment)
      (Renaming.weaken current)⟩
    firstDensity secondDensity
    (weakenedDensity (encoding := encoding) currentType forwardMeaning)
    (weakenedDensity (encoding := encoding) currentType backwardMeaning) f
    (J.exhibit : ChurchValue (FirstOrderContext.cons auxiliaryType
      (FirstOrderContext.cons currentType environment)) .nnreal)
    (fun parameter function measurable => J.change f.evidence.pure parameter function measurable)
    (fun parameter => Measure.AE.mono (support parameter) fun _ supported =>
      Measure.AE.mono supported fun _ vanishes zero => by
        rcases NNReal.mul_eq_zero_iff.mp zero with source | unit
        · rw [vanishes source]
          exact NNReal.zero_mul _
        · simp only [ChurchValue.eval, weakenedDensity, unitDensity, Phrase.eval] at unit
          exact absurd unit (nnrealLiteral_ne_zero _ (by decide)))

end Preserving

end RePPL.Ag.Templates
