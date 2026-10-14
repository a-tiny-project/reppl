import RePPL.Ag.Continuous.Deterministic
import Problib.Measure.Real.Scale
import Problib.Measure.Real.Affine
import Problib.Measure.Real.Finiteness
import Problib.Measure.Kernel.Product
import Problib.Measure.Kernel.Measurable

/-! # Jacobian requests

A map that changes volume changes every density read through it by a factor,
its Jacobian. The request `Jacobian f ν ν'` asks for that factor as code: a
nonnegative Church value `J` over the map's input such that `f`, weighted by
`J`, carries the reference `ν` to `ν'`,

  ∫ ν (fun x => J x · g (f x)) = ∫ ν' g   for every measurable `g ≥ 0`,

the equation `(ν.withDensity J).map f = ν'` read through integrals. The answer
is the code `J` and that certificate.

The map is a pure Church value over one bound value (`JacobianAnswer`), or
over the two an SMCP3 move reads, a lane's value `x` and an auxiliary `u`
(`PairJacobianAnswer`). The two-value request takes each reference as an
iterated integral, `ν` over `x` and then `ρ` over `u`, the form of the SMCP3
template's `preserves`, so an answer to it is that obligation discharged.

The rules here answer affine maps of the line at Lebesgue references, and
pairs of answered maps. `RePPL/Ag/Continuous/LineJacobian.lean` adds the
registered bijections, such as `exp`, and their compositions with these.

- Scaling `t · x` by a nonzero value `t` that reads only the parameters has
  Jacobian `|t|` (`lintegral_volume_scale_jacobian`), delivered as any code
  that agrees with it (`jacobianScaleWith`). A literal `c` delivers the
  literal `|c|`, and a positive value `p` delivers `p`. A translation `x + t`
  or `t + x` by such a value has Jacobian one (`lintegral_volume_translate`),
  and so has negation `-x` (`lintegral_volume_neg`). Each also applies over an
  answered map, so `c · (x + b)` and `-(c · x) + b` are answered, with the
  product of the factors. The identity has Jacobian one at any reference.
- A pair that keeps the auxiliary, `(f x, u)`, has the Jacobian of `f` when
  the auxiliary's references agree (`pairKeep`). A diagonal pair
  `(f x, h u)` has the product of the two Jacobians (`pairDiagonal`). The swap
  `(u, x)` has Jacobian one when it exchanges the references (`pairSwap`),
  by Tonelli.

Every reference a Tonelli step integrates over last carries its s-finite
presentation as a premise. `derive` closes it for Lebesgue measure and for a
program's law (`RePPL/Ag/Derive/Jacobian.lean`).
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

variable {α : Type} {context : Ctx} (environment : FirstOrderContext context)
  (encode : α → Env base context)

/-! ### One bound value -/

section Map

variable {input output : Ty} (inputType : FirstOrder input) (outputType : FirstOrder output)

/-- A map over one bound value: a pure, measurable Church value, denoting its
reading at each parameter. -/
@[implicit_reducible] def churchMapSubject : Subject (α → input.denote base → output.denote base) where
  Source := (context, input) ⊢ output
  denotes map function :=
    ∃ evidence : ValueEvidence (FirstOrderContext.cons inputType environment) outputType map,
      ∀ parameter value,
        map.eval base evidence.pure (value, encode parameter) = function parameter value
  functional := fun ⟨_, left⟩ ⟨_, right⟩ =>
    funext fun parameter => funext fun value =>
      (left parameter value).symm.trans (right parameter value)

/-- The Jacobian request at references `ν` and `ν'`: a factor under which the
map carries `ν` to `ν'`. -/
@[implicit_reducible] def jacobianRequest {β γ : Type} {inputSpace : Space β} {outputSpace : Space γ}
    (delivery : Interface (α → β → ENNReal))
    (reference : α → Measure inputSpace) (reference' : α → Measure outputSpace) :
    Request (α → β → γ) :=
  request delivery fun map jacobian => ∀ parameter (function : γ → ENNReal),
    ENNRealMeasurable outputSpace function →
      lintegral (reference parameter) (fun value =>
          ENNReal.mul (jacobian parameter value) (function (map parameter value))) =
        lintegral (reference' parameter) function

/-- A Jacobian of a map over one bound value, delivered as Church code over
the same value. -/
abbrev JacobianAnswer (map : (context, input) ⊢ output)
    (reference : α → Measure inputType.space) (reference' : α → Measure outputType.space) :=
  Answer (churchMapSubject environment encode inputType outputType)
    (jacobianRequest (churchDensityFamily environment inputType encode) reference reference') map

variable {environment encode inputType outputType}

/-- Answer the request from the change of variables at the delivered code. -/
@[macro_inline] def JacobianAnswer.ofChange {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (evidence : ValueEvidence (FirstOrderContext.cons inputType environment) outputType map)
    (exhibit : ChurchValue (FirstOrderContext.cons inputType environment) .nnreal)
    (change : ∀ parameter (function : output.denote base → ENNReal),
      ENNRealMeasurable outputType.space function →
        lintegral (reference parameter) (fun value =>
            ENNReal.mul (.finite (exhibit.eval (value, encode parameter)))
              (function (map.eval base evidence.pure (value, encode parameter)))) =
          lintegral (reference' parameter) function) :
    JacobianAnswer environment encode inputType outputType map reference reference' where
  exhibit := exhibit
  ledger := .nil
  holds := ⟨_, _, ⟨evidence, fun _ _ => rfl⟩, change, fun _ _ => rfl⟩

/-- The change of variables an answer certifies, read at its code. -/
theorem JacobianAnswer.change {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (answer : JacobianAnswer environment encode inputType outputType map reference reference')
    (pure : Pure map) (parameter : α) (function : output.denote base → ENNReal)
    (measurable : ENNRealMeasurable outputType.space function) :
    lintegral (reference parameter) (fun value =>
        ENNReal.mul (.finite (answer.exhibit.eval (value, encode parameter)))
          (function (map.eval base pure (value, encode parameter)))) =
      lintegral (reference' parameter) function := by
  obtain ⟨target, witness, ⟨_, denotes⟩, satisfies, realizes⟩ := answer.holds
  have jacobian : witness = fun parameter value =>
      ENNReal.finite (answer.exhibit.eval (value, encode parameter)) :=
    funext fun parameter => funext fun value => (realizes parameter value).symm
  have mapped : target = fun parameter value => map.eval base pure (value, encode parameter) :=
    funext fun parameter => funext fun value => (denotes parameter value).symm
  subst jacobian mapped
  exact satisfies parameter function measurable

/-- An answered map is pure. -/
theorem JacobianAnswer.pure {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (answer : JacobianAnswer environment encode inputType outputType map reference reference') :
    Pure map :=
  let ⟨_, _, ⟨evidence, _⟩, _⟩ := answer.holds
  evidence.pure

/-- An answered map is measurable. -/
theorem JacobianAnswer.valueMeasurable {map : (context, input) ⊢ output}
    {reference : α → Measure inputType.space} {reference' : α → Measure outputType.space}
    (answer : JacobianAnswer environment encode inputType outputType map reference reference') :
    ValueMeasurable (FirstOrderContext.cons inputType environment) outputType map answer.pure :=
  let ⟨_, _, ⟨evidence, _⟩, _⟩ := answer.holds
  evidence.measurable

/-- A value read beneath one unused binder reads the environment below it. -/
theorem weaken_eval {bound ty : Ty} {scope : Ctx} {map : scope ⊢ ty}
    (weakenedPure : Pure (map.weaken bound)) (pure : Pure map) (value : bound.denote base)
    (rest : Env base scope) :
    (map.weaken bound).eval base weakenedPure (value, rest) = map.eval base pure rest := by
  simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]

end Map

/-- A program's law at a parameter is s-finite. -/
noncomputable def lawSFinite {ty : Ty} {result : FirstOrder ty} {grade : Grade}
    {program : Code context grade ty} (meaning : Interpretation environment result program)
    {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) (parameter : α) :
    Measure.SFinite ((⟦meaning⟧.precomp encode measurable) parameter) :=
  (meaning.meaning.sfinite.precomp encode measurable).measure parameter

/-! ### Literal factors -/

/-- The literal `1` read as an extended real. -/
theorem literal_one : ENNReal.finite (base.nnrealLiteral 1) = ENNReal.one :=
  congrArg ENNReal.finite NNReal.ofRat_one

/-- A rational literal is positive as a real exactly when it is positive. -/
theorem ofRat_positive {factor : Rat} (positive : 0 < factor) :
    lt zero (selection.ofRat factor) := by
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 factor).mpr positive

theorem ofRat_ne_zero_of_positive {factor : Rat} (positive : 0 < factor) :
    selection.ofRat factor ≠ zero := fun vanishes =>
  lt_irrefl zero (vanishes ▸ ofRat_positive positive)

theorem neg_positive {factor : Rat} (negative : factor < 0) : 0 < -factor :=
  Rat.neg_lt_neg negative

/-- The literal `c > 0` is the Jacobian of scaling by `c`. -/
theorem literal_scaleJacobian {factor : Rat} (positive : 0 < factor) :
    ENNReal.finite (base.nnrealLiteral ⟨factor, Rat.le_of_lt positive⟩) =
      scaleJacobian (selection.ofRat factor) := by
  rw [scaleJacobian_of_positive (ofRat_positive positive),
    ENNReal.ofReal_of_nonnegative (ofRat_positive positive).1]
  rfl

/-- The literal `-c`, for `c < 0`, is the Jacobian of scaling by `c`. -/
theorem literal_scaleJacobian_negative {factor : Rat} (negative : factor < 0) :
    ENNReal.finite (base.nnrealLiteral ⟨-factor, Rat.le_of_lt (neg_positive negative)⟩) =
      scaleJacobian (selection.ofRat factor) := by
  have flipped : lt (selection.ofRat factor) zero := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff factor 0).mpr negative
  have reflected := ofRat_positive (neg_positive negative)
  rw [scaleJacobian_of_negative flipped, ← ofRat_neg,
    ENNReal.ofReal_of_nonnegative reflected.1]
  rfl

theorem ofRat_ne_zero_of_negative {factor : Rat} (negative : factor < 0) :
    selection.ofRat factor ≠ zero := fun vanishes => by
  have flipped : lt (selection.ofRat factor) zero := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff factor 0).mpr negative
  rw [vanishes] at flipped
  exact lt_irrefl zero flipped

/-- A positive value read as a density is its real inclusion. -/
theorem finite_positiveToNNReal (value : base.positive) :
    ENNReal.finite (base.positiveToNNReal value) = ENNReal.ofReal value.val :=
  (ENNReal.ofReal_of_nonnegative value.property.1).symm

/-! ### Rules on the line -/

section Line

variable {environment encode}

/-- Lebesgue measure at every parameter. -/
noncomputable abbrev lebesgueAt : α → Measure FirstOrder.real.space := fun _ => volume

/-- The unit code. -/
def oneValue {bound : Ctx} (boundEnvironment : FirstOrderContext bound) :
    ChurchValue boundEnvironment .nnreal :=
  ⟨.nnrat 1, ⟨rfl, ValueMeasurable.nnrat _ 1⟩⟩

/-- The identity has Jacobian one at any reference. -/
@[macro_inline] def jacobianIdentity {input : Ty} {inputType : FirstOrder input}
    (reference : α → Measure inputType.space) :
    JacobianAnswer environment encode inputType inputType (.var .head) reference reference :=
  .ofChange ⟨_, ValueMeasurable.var _ .head⟩ (oneValue _) fun _ _ _ =>
    lintegral_congr _ fun _ =>
      (congrArg (ENNReal.mul · _) literal_one).trans (ENNReal.one_mul _)

/-- The evidence of a value beneath one unused binder. -/
@[implicit_reducible] def weakenValue {scope : Ctx} {scopeEnvironment : FirstOrderContext scope}
    {ty : Ty} {result : FirstOrder ty} {value : scope ⊢ ty}
    (evidence : ValueEvidence scopeEnvironment result value) {bound : Ty}
    (boundType : FirstOrder bound) :
    ValueEvidence (FirstOrderContext.cons boundType scopeEnvironment) result (value.weaken bound) :=
  ((⟨value, evidence⟩ : ChurchValue scopeEnvironment result).weaken boundType).evidence

/-- Scaling by a value `t` that reads only the parameters has Jacobian `|t|`,
delivered as any code that agrees with it. -/
@[macro_inline] def jacobianScaleWith {factor : context ⊢ .real}
    (factorEvidence : ValueEvidence environment FirstOrder.real factor)
    (exhibit : ChurchValue (FirstOrderContext.cons FirstOrder.real environment) .nnreal)
    (agrees : ∀ parameter value, ENNReal.finite (exhibit.eval (value, encode parameter)) =
      scaleJacobian (factor.eval base factorEvidence.pure (encode parameter)))
    (nonzero : ∀ parameter, factor.eval base factorEvidence.pure (encode parameter) ≠ zero) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realMul (factor.weaken .real) (.var .head)) lebesgueAt lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.realMul (weakenValue factorEvidence FirstOrder.real).measurable
      (ValueMeasurable.var _ .head)⟩ exhibit
    fun parameter function measurable => by
      refine (lintegral_congr _ fun value => ?_).trans
        (lintegral_volume_scale_jacobian _ (nonzero parameter) measurable)
      show ENNReal.mul _ (function (mul ((factor.weaken .real).eval base
        (weakenValue factorEvidence FirstOrder.real).pure (value, encode parameter)) value)) = _
      rw [agrees, weaken_eval _ factorEvidence.pure]

/-- Scaling by a positive literal `c` has Jacobian `c`. -/
@[macro_inline] def jacobianScale (factor : Rat) (positive : 0 < factor) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realMul (.real factor) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianScaleWith (factor := .real factor) ⟨rfl, ValueMeasurable.real _ factor⟩
    ⟨.nnrat ⟨factor, Rat.le_of_lt positive⟩, ⟨rfl, ValueMeasurable.nnrat _ _⟩⟩
    (fun _ _ => literal_scaleJacobian positive) (fun _ => ofRat_ne_zero_of_positive positive)

/-- Scaling by a negative literal `c` has Jacobian `-c`. -/
@[macro_inline] def jacobianScaleNegative (factor : Rat) (negative : factor < 0) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realMul (.real factor) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianScaleWith (factor := .real factor) ⟨rfl, ValueMeasurable.real _ factor⟩
    ⟨.nnrat ⟨-factor, Rat.le_of_lt (neg_positive negative)⟩,
      ⟨rfl, ValueMeasurable.nnrat _ _⟩⟩
    (fun _ _ => literal_scaleJacobian_negative negative)
    (fun _ => ofRat_ne_zero_of_negative negative)

/-- A positive value read beneath one binder, as a Jacobian. -/
@[implicit_reducible] def positiveExhibit {factor : context ⊢ .positive}
    (factorEvidence : ValueEvidence environment FirstOrder.positive factor) {input : Ty}
    (inputType : FirstOrder input) :
    ChurchValue (FirstOrderContext.cons inputType environment) .nnreal :=
  ⟨.positiveToNNReal (factor.weaken input),
    ⟨_, ValueMeasurable.positiveToNNReal (weakenValue factorEvidence inputType).measurable⟩⟩

theorem positiveExhibit_agrees {factor : context ⊢ .positive}
    (factorEvidence : ValueEvidence environment FirstOrder.positive factor) {input : Ty}
    (inputType : FirstOrder input) (parameter : α) (value : input.denote base) :
    ENNReal.finite ((positiveExhibit factorEvidence inputType).eval (value, encode parameter)) =
      scaleJacobian ((Phrase.positiveToReal factor).eval base factorEvidence.pure
        (encode parameter)) := by
  show ENNReal.finite (base.positiveToNNReal ((factor.weaken input).eval base
    (weakenValue factorEvidence inputType).pure (value, encode parameter))) = _
  rw [weaken_eval _ factorEvidence.pure, finite_positiveToNNReal]
  exact (scaleJacobian_of_positive (factor.eval base factorEvidence.pure _).property).symm

/-- Scaling by a positive value `p` that reads only the parameters has
Jacobian `p`. -/
@[macro_inline] def jacobianScaleBy {factor : context ⊢ .positive}
    (factorEvidence : ValueEvidence environment FirstOrder.positive factor) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realMul (.positiveToReal (factor.weaken .real)) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianScaleWith (factor := .positiveToReal factor)
    ⟨factorEvidence.pure, ValueMeasurable.positiveToReal factorEvidence.measurable⟩
    (positiveExhibit factorEvidence FirstOrder.real)
    (positiveExhibit_agrees factorEvidence FirstOrder.real)
    fun _ => nonzero_of_positive (factor.eval base factorEvidence.pure _).property

/-- Negation has Jacobian one. -/
@[macro_inline] def jacobianNeg :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realNeg (.var .head)) lebesgueAt lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.realNeg (ValueMeasurable.var _ .head)⟩ (oneValue _)
    fun _ function measurable => by
      show lintegral volume (fun value => ENNReal.mul (ENNReal.finite (base.nnrealLiteral 1))
          (function (neg value))) = _
      rw [literal_one]
      exact (lintegral_congr _ fun _ => ENNReal.one_mul _).trans (lintegral_volume_neg measurable)

/-! Each rule above also applies over an answered map, multiplying the inner
Jacobian by its own factor. -/

variable {input : Ty} {inputType : FirstOrder input} {map : (context, input) ⊢ .real}
  {reference : α → Measure inputType.space}

/-- Scaling an answered map by a value `t` that reads only the parameters
multiplies its Jacobian by `|t|`, delivered as any code that agrees with it. -/
@[macro_inline] def jacobianScaleWithOf {factor : context ⊢ .real}
    (factorEvidence : ValueEvidence environment FirstOrder.real factor)
    (exhibit : ChurchValue (FirstOrderContext.cons inputType environment) .nnreal)
    (agrees : ∀ parameter value, ENNReal.finite (exhibit.eval (value, encode parameter)) =
      scaleJacobian (factor.eval base factorEvidence.pure (encode parameter)))
    (nonzero : ∀ parameter, factor.eval base factorEvidence.pure (encode parameter) ≠ zero)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realMul (factor.weaken input) map) reference lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.realMul (weakenValue factorEvidence inputType).measurable
      inner.valueMeasurable⟩ (exhibit.mul inner.exhibit)
    fun parameter function measurable => by
      have scaled : ENNRealMeasurable borel (fun value => ENNReal.mul
          (scaleJacobian (factor.eval base factorEvidence.pure (encode parameter)))
          (function (mul (factor.eval base factorEvidence.pure (encode parameter)) value))) :=
        ENNRealMeasurable.mul (ENNRealMeasurable.constant _ _)
          (measurable.comp (scale_measurable_any _))
      refine Eq.trans ?_ ((inner.change inner.pure parameter _ scaled).trans
        (lintegral_volume_scale_jacobian _ (nonzero parameter) measurable))
      refine lintegral_congr _ fun value => ?_
      show ENNReal.mul _ (function (mul ((factor.weaken input).eval base
        (weakenValue factorEvidence inputType).pure (value, encode parameter)) _)) = _
      rw [ChurchValue.mul_eval_finite, agrees, weaken_eval _ factorEvidence.pure,
        ENNReal.mul_comm (scaleJacobian _), ENNReal.mul_assoc]

/-- Scaling an answered map by a positive literal `c` multiplies its Jacobian
by `c`. -/
@[macro_inline] def jacobianScaleOf (factor : Rat) (positive : 0 < factor)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realMul (.real factor) map) reference lebesgueAt :=
  jacobianScaleWithOf (factor := .real factor) ⟨rfl, ValueMeasurable.real _ factor⟩
    ⟨.nnrat ⟨factor, Rat.le_of_lt positive⟩, ⟨rfl, ValueMeasurable.nnrat _ _⟩⟩
    (fun _ _ => literal_scaleJacobian positive) (fun _ => ofRat_ne_zero_of_positive positive)
    inner

/-- Scaling an answered map by a negative literal `c` multiplies its Jacobian
by `-c`. -/
@[macro_inline] def jacobianScaleNegativeOf (factor : Rat) (negative : factor < 0)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realMul (.real factor) map) reference lebesgueAt :=
  jacobianScaleWithOf (factor := .real factor) ⟨rfl, ValueMeasurable.real _ factor⟩
    ⟨.nnrat ⟨-factor, Rat.le_of_lt (neg_positive negative)⟩,
      ⟨rfl, ValueMeasurable.nnrat _ _⟩⟩
    (fun _ _ => literal_scaleJacobian_negative negative)
    (fun _ => ofRat_ne_zero_of_negative negative) inner

/-- Scaling an answered map by a positive value `p` that reads only the
parameters multiplies its Jacobian by `p`. -/
@[macro_inline] def jacobianScaleByOf {factor : context ⊢ .positive}
    (factorEvidence : ValueEvidence environment FirstOrder.positive factor)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realMul (.positiveToReal (factor.weaken input)) map) reference lebesgueAt :=
  jacobianScaleWithOf (factor := .positiveToReal factor)
    ⟨factorEvidence.pure, ValueMeasurable.positiveToReal factorEvidence.measurable⟩
    (positiveExhibit factorEvidence inputType)
    (positiveExhibit_agrees factorEvidence inputType)
    (fun _ => nonzero_of_positive (factor.eval base factorEvidence.pure _).property) inner

/-- Translating an answered map on the right by a value that reads only the
parameters keeps its Jacobian. -/
@[macro_inline] def jacobianShiftByOf {shift : context ⊢ .real}
    (shiftEvidence : ValueEvidence environment FirstOrder.real shift)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realAdd map (shift.weaken input)) reference lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.realAdd inner.valueMeasurable
      (weakenValue shiftEvidence inputType).measurable⟩
    inner.exhibit fun parameter function measurable => by
      refine Eq.trans (lintegral_congr _ fun value => ?_) ((inner.change inner.pure parameter
          (fun value => function
            (add value (shift.eval base shiftEvidence.pure (encode parameter))))
          (measurable.comp (measurable_add (MeasurableMap.identity borel)
            (MeasurableMap.constant borel borel _)))).trans
        ((lintegral_congr _ fun value => by rw [add_comm]).trans
          (lintegral_volume_translate _ measurable)))
      show ENNReal.mul _ (function (add _ ((shift.weaken input).eval base
        (weakenValue shiftEvidence inputType).pure (value, encode parameter)))) = _
      rw [weaken_eval _ shiftEvidence.pure]

/-- Translating an answered map on the left by a value that reads only the
parameters keeps its Jacobian. -/
@[macro_inline] def jacobianShiftByLeftOf {shift : context ⊢ .real}
    (shiftEvidence : ValueEvidence environment FirstOrder.real shift)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realAdd (shift.weaken input) map) reference lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.realAdd (weakenValue shiftEvidence inputType).measurable
      inner.valueMeasurable⟩
    inner.exhibit fun parameter function measurable => by
      refine Eq.trans (lintegral_congr _ fun value => ?_) ((inner.change inner.pure parameter
          (fun value => function
            (add (shift.eval base shiftEvidence.pure (encode parameter)) value))
          (measurable.comp (translate_measurable _))).trans
        (lintegral_volume_translate _ measurable))
      show ENNReal.mul _ (function (add ((shift.weaken input).eval base
        (weakenValue shiftEvidence inputType).pure (value, encode parameter)) _)) = _
      rw [weaken_eval _ shiftEvidence.pure]

/-- Translating an answered map on the right by a literal keeps its Jacobian. -/
@[macro_inline] def jacobianTranslateOf (shift : Rat)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realAdd map (.real shift)) reference lebesgueAt :=
  jacobianShiftByOf (shift := .real shift) ⟨rfl, ValueMeasurable.real _ shift⟩ inner

/-- Translating an answered map on the left by a literal keeps its Jacobian. -/
@[macro_inline] def jacobianTranslateLeftOf (shift : Rat)
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real
      (.realAdd (.real shift) map) reference lebesgueAt :=
  jacobianShiftByLeftOf (shift := .real shift) ⟨rfl, ValueMeasurable.real _ shift⟩ inner

/-- Negating an answered map keeps its Jacobian. -/
@[macro_inline] def jacobianNegOf
    (inner : JacobianAnswer environment encode inputType FirstOrder.real map reference
      lebesgueAt) :
    JacobianAnswer environment encode inputType FirstOrder.real (.realNeg map) reference
      lebesgueAt :=
  .ofChange ⟨_, ValueMeasurable.realNeg inner.valueMeasurable⟩ inner.exhibit
    fun parameter function measurable =>
      (inner.change inner.pure parameter (fun value => function (neg value))
          (measurable.comp neg_measurable)).trans (lintegral_volume_neg measurable)

/-- Translation on the right by a value that reads only the parameters has
Jacobian one. -/
@[macro_inline] def jacobianShiftBy {shift : context ⊢ .real}
    (shiftEvidence : ValueEvidence environment FirstOrder.real shift) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realAdd (.var .head) (shift.weaken .real)) lebesgueAt lebesgueAt :=
  jacobianShiftByOf shiftEvidence (jacobianIdentity lebesgueAt)

/-- Translation on the left by a value that reads only the parameters has
Jacobian one. -/
@[macro_inline] def jacobianShiftByLeft {shift : context ⊢ .real}
    (shiftEvidence : ValueEvidence environment FirstOrder.real shift) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realAdd (shift.weaken .real) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianShiftByLeftOf shiftEvidence (jacobianIdentity lebesgueAt)

/-- Translation by a literal on the right has Jacobian one. -/
@[macro_inline] def jacobianTranslate (shift : Rat) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realAdd (.var .head) (.real shift)) lebesgueAt lebesgueAt :=
  jacobianShiftBy (shift := .real shift) ⟨rfl, ValueMeasurable.real _ shift⟩

/-- Translation by a literal on the left has Jacobian one. -/
@[macro_inline] def jacobianTranslateLeft (shift : Rat) :
    JacobianAnswer environment encode FirstOrder.real FirstOrder.real
      (.realAdd (.real shift) (.var .head)) lebesgueAt lebesgueAt :=
  jacobianShiftByLeft (shift := .real shift) ⟨rfl, ValueMeasurable.real _ shift⟩

end Line

/-! ### A lane's value and an auxiliary -/

section Pair

variable {current auxiliary next reverse : Ty} (currentType : FirstOrder current)
  (auxiliaryType : FirstOrder auxiliary) (nextType : FirstOrder next)
  (reverseType : FirstOrder reverse)

/-- A map over a lane's value and an auxiliary, the transform an SMCP3 move
applies. -/
def churchPairMapSubject :
    Subject (α → current.denote base → auxiliary.denote base →
      next.denote base × reverse.denote base) where
  Source := (context, current, auxiliary) ⊢ next × reverse
  denotes map function :=
    ∃ evidence : ValueEvidence
        (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
        (.product nextType reverseType) map,
      ∀ parameter value auxiliaryValue,
        map.eval base evidence.pure (auxiliaryValue, value, encode parameter) =
          function parameter value auxiliaryValue
  functional := fun ⟨_, left⟩ ⟨_, right⟩ =>
    funext fun parameter => funext fun value => funext fun auxiliaryValue =>
      (left parameter value auxiliaryValue).symm.trans (right parameter value auxiliaryValue)

/-- A factor over a lane's value and an auxiliary, delivered as Church code
over both. -/
def churchPairDensityFamily :
    Interface (α → current.denote base → auxiliary.denote base → ENNReal) where
  Exhibit := ChurchValue
    (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment)) .nnreal
  realizes delivered jacobian := ∀ parameter value auxiliaryValue,
    ENNReal.finite (delivered.eval (auxiliaryValue, value, encode parameter)) =
      jacobian parameter value auxiliaryValue

/-- The Jacobian request for a transform `(x, u) ↦ (y, v)`: `x` is integrated
against `ν` and then `u` against `ρ`, and `y` against `ν'` and then `v`
against `ρ'`. -/
def pairJacobianRequest {X U Y V : Type} {spaceX : Space X} {spaceU : Space U}
    {spaceY : Space Y} {spaceV : Space V} (delivery : Interface (α → X → U → ENNReal))
    (reference : α → Measure spaceX) (forward : α → Measure spaceU)
    (reference' : α → Measure spaceY) (backward : α → Measure spaceV) :
    Request (α → X → U → Y × V) :=
  request delivery fun map jacobian => ∀ parameter (function : Y × V → ENNReal),
    ENNRealMeasurable (Space.product spaceY spaceV) function →
      lintegral (reference parameter) (fun value =>
          lintegral (forward parameter) (fun auxiliaryValue =>
            ENNReal.mul (jacobian parameter value auxiliaryValue)
              (function (map parameter value auxiliaryValue)))) =
        lintegral (reference' parameter) (fun nextValue =>
          lintegral (backward parameter) (fun reverseValue => function (nextValue, reverseValue)))

/-- A Jacobian of an SMCP3 transform, delivered as Church code over the lane's
value and the auxiliary. -/
abbrev PairJacobianAnswer (map : (context, current, auxiliary) ⊢ next × reverse)
    (reference : α → Measure currentType.space) (forward : α → Measure auxiliaryType.space)
    (reference' : α → Measure nextType.space) (backward : α → Measure reverseType.space) :=
  Answer (churchPairMapSubject environment encode currentType auxiliaryType nextType reverseType)
    (pairJacobianRequest (churchPairDensityFamily environment encode currentType auxiliaryType)
      reference forward reference' backward) map

variable {environment encode currentType auxiliaryType nextType reverseType}
  {reference : α → Measure currentType.space} {forward : α → Measure auxiliaryType.space}
  {reference' : α → Measure nextType.space} {backward : α → Measure reverseType.space}

/-- Answer the request from the change of variables at the delivered code. -/
@[macro_inline] def PairJacobianAnswer.ofChange
    {map : (context, current, auxiliary) ⊢ next × reverse}
    (evidence : ValueEvidence
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      (.product nextType reverseType) map)
    (exhibit : ChurchValue
      (FirstOrderContext.cons auxiliaryType (FirstOrderContext.cons currentType environment))
      .nnreal)
    (change : ∀ parameter (function : next.denote base × reverse.denote base → ENNReal),
      ENNRealMeasurable (Space.product nextType.space reverseType.space) function →
        lintegral (reference parameter) (fun value =>
            lintegral (forward parameter) (fun auxiliaryValue =>
              ENNReal.mul (.finite (exhibit.eval (auxiliaryValue, value, encode parameter)))
                (function (map.eval base evidence.pure
                  (auxiliaryValue, value, encode parameter))))) =
          lintegral (reference' parameter) (fun nextValue =>
            lintegral (backward parameter) (fun reverseValue =>
              function (nextValue, reverseValue)))) :
    PairJacobianAnswer environment encode currentType auxiliaryType nextType reverseType map
      reference forward reference' backward where
  exhibit := exhibit
  ledger := .nil
  holds := ⟨_, _, ⟨evidence, fun _ _ _ => rfl⟩, change, fun _ _ _ => rfl⟩

/-- The change of variables an answer certifies, read at its code. -/
theorem PairJacobianAnswer.change {map : (context, current, auxiliary) ⊢ next × reverse}
    (answer : PairJacobianAnswer environment encode currentType auxiliaryType nextType
      reverseType map reference forward reference' backward)
    (pure : Pure map) (parameter : α)
    (function : next.denote base × reverse.denote base → ENNReal)
    (measurable : ENNRealMeasurable (Space.product nextType.space reverseType.space) function) :
    lintegral (reference parameter) (fun value =>
        lintegral (forward parameter) (fun auxiliaryValue =>
          ENNReal.mul (.finite (answer.exhibit.eval (auxiliaryValue, value, encode parameter)))
            (function (map.eval base pure (auxiliaryValue, value, encode parameter))))) =
      lintegral (reference' parameter) (fun nextValue =>
        lintegral (backward parameter) (fun reverseValue =>
          function (nextValue, reverseValue))) := by
  obtain ⟨target, witness, ⟨_, denotes⟩, satisfies, realizes⟩ := answer.holds
  have jacobian : witness = fun parameter value auxiliaryValue =>
      ENNReal.finite (answer.exhibit.eval (auxiliaryValue, value, encode parameter)) :=
    funext fun parameter => funext fun value => funext fun auxiliaryValue =>
      (realizes parameter value auxiliaryValue).symm
  have mapped : target = fun parameter value auxiliaryValue =>
      map.eval base pure (auxiliaryValue, value, encode parameter) :=
    funext fun parameter => funext fun value => funext fun auxiliaryValue =>
      (denotes parameter value auxiliaryValue).symm
  subst jacobian mapped
  exact satisfies parameter function measurable

/-- Integrating the second coordinate against an s-finite measure is
measurable in the first. -/
theorem lintegral_second_measurable {X V : Type} {spaceX : Space X} {spaceV : Space V}
    (measure : Measure spaceV) (finite : Measure.SFinite measure) {function : X × V → ENNReal}
    (measurable : ENNRealMeasurable (Space.product spaceX spaceV) function) :
    ENNRealMeasurable spaceX (fun value =>
      lintegral measure (fun second => function (value, second))) := by
  have joint := Kernel.lintegral_measurable_joint (Kernel.const spaceX measure)
    (Kernel.IsSFinite.const spaceX finite)
    (function := fun value second => function (value, second))
    measurable
  simpa only [Kernel.const_apply] using joint

/-- A transform that keeps the auxiliary has the Jacobian of its map on the
lane's value, when the auxiliary's two references agree. -/
@[macro_inline] def pairKeep {map : (context, current) ⊢ next}
    (law : α → Measure auxiliaryType.space)
    (lawFinite : ∀ parameter, Measure.SFinite (law parameter))
    (inner : JacobianAnswer environment encode currentType nextType map reference reference') :
    PairJacobianAnswer environment encode currentType auxiliaryType nextType auxiliaryType
      (.pair (map.weaken auxiliary) (.var .head)) reference law reference' law :=
  .ofChange ⟨_, ValueMeasurable.pair
      (ValueMeasurable.rename inner.valueMeasurable _ (Renaming.weaken auxiliary))
      (ValueMeasurable.var _ .head)⟩
    (inner.exhibit.weaken auxiliaryType) fun parameter function measurable => by
      refine Eq.trans ?_ (inner.change inner.pure parameter _
        (lintegral_second_measurable (law parameter) (lawFinite parameter) measurable))
      refine lintegral_congr _ fun value => ?_
      refine Eq.trans ?_ (lintegral_smul _ _ (measurable.comp (Space.pair_measurable
        (MeasurableMap.constant _ _ _) (MeasurableMap.identity _))))
      refine lintegral_congr _ fun auxiliaryValue => ?_
      rw [ChurchValue.weaken_eval]
      exact congrArg (fun point => ENNReal.mul _ (function (point, auxiliaryValue)))
        (weaken_eval _ inner.pure _ _)

/-- The swap `(x, u) ↦ (u, x)` has Jacobian one when it exchanges the
references, by Tonelli. -/
@[macro_inline] def pairSwap (reference : α → Measure currentType.space)
    (referenceFinite : ∀ parameter, Measure.SFinite (reference parameter))
    (law : α → Measure auxiliaryType.space)
    (lawFinite : ∀ parameter, Measure.SFinite (law parameter)) :
    PairJacobianAnswer environment encode currentType auxiliaryType auxiliaryType currentType
      (.pair (.var .head) (.var (.tail .head))) reference law law reference :=
  .ofChange ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ .head)
      (ValueMeasurable.var _ (.tail .head))⟩ (oneValue _) fun parameter function measurable =>
    (lintegral_congr _ fun _ => lintegral_congr _ fun _ =>
      (congrArg (ENNReal.mul · _) literal_one).trans (ENNReal.one_mul _)).trans
      (lintegral_lintegral_swap _ _ (referenceFinite parameter) (lawFinite parameter)
        (function := fun pair => function (pair.2, pair.1))
        (measurable.comp (Space.swap_measurable _ _)))

/-- A diagonal transform `(x, u) ↦ (f x, h u)` has the product of the two
Jacobians. -/
@[macro_inline] def pairDiagonal {first : (context, current) ⊢ next}
    {second : (context, auxiliary) ⊢ reverse}
    (backwardFinite : ∀ parameter, Measure.SFinite (backward parameter))
    (firstAnswer : JacobianAnswer environment encode currentType nextType first reference
      reference')
    (secondAnswer : JacobianAnswer environment encode auxiliaryType reverseType second forward
      backward) :
    PairJacobianAnswer environment encode currentType auxiliaryType nextType reverseType
      (.pair (first.weaken auxiliary) (second.rename (Renaming.lift (Renaming.weaken current))))
      reference forward reference' backward :=
  .ofChange ⟨_, ValueMeasurable.pair
      (ValueMeasurable.rename firstAnswer.valueMeasurable _ (Renaming.weaken auxiliary))
      (ValueMeasurable.rename secondAnswer.valueMeasurable _
        (Renaming.lift (Renaming.weaken current)))⟩
    ((firstAnswer.exhibit.weaken auxiliaryType).mul
      ⟨secondAnswer.exhibit.value.rename (Renaming.lift (Renaming.weaken current)),
        ⟨_, ValueMeasurable.rename secondAnswer.exhibit.evidence.measurable _ _⟩⟩)
    fun parameter function measurable => by
      refine Eq.trans ?_ (firstAnswer.change firstAnswer.pure parameter _
        (lintegral_second_measurable (backward parameter) (backwardFinite parameter)
          measurable))
      refine lintegral_congr _ fun value => ?_
      have inner := secondAnswer.change secondAnswer.pure parameter
        (fun reverseValue =>
          function (first.eval base firstAnswer.pure (value, encode parameter), reverseValue))
        (measurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ _)
          (MeasurableMap.identity _)))
      refine Eq.trans ?_ (congrArg (ENNReal.mul _) inner)
      have atParameter : MeasurableMap auxiliaryType.space
          (FirstOrderContext.cons auxiliaryType environment).space
          (fun auxiliaryValue => (auxiliaryValue, encode parameter)) :=
        Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)
      refine Eq.trans ?_ (lintegral_smul _ _ (ENNRealMeasurable.mul
        (ennreal_of_nnreal_measurable
          (MeasurableMap.comp secondAnswer.exhibit.evidence.measurable atParameter))
        (measurable.comp (Space.pair_measurable (MeasurableMap.constant _ _ _)
          (MeasurableMap.comp secondAnswer.valueMeasurable atParameter)))))
      refine lintegral_congr _ fun auxiliaryValue => ?_
      rw [ChurchValue.mul_eval_finite, ChurchValue.weaken_eval, ENNReal.mul_assoc]
      simp only [ChurchValue.eval, Phrase.eval_rename, JDen.comap, Renaming.eval_lift,
        Renaming.eval_weaken]
      refine congrArg (fun point => ENNReal.mul _ (ENNReal.mul _ (function point)))
        (Prod.ext (weaken_eval _ firstAnswer.pure _ _) ?_)
      show (second.rename (Renaming.lift (Renaming.weaken current))).eval base _
          (auxiliaryValue, value, encode parameter) = _
      simp only [Phrase.eval_rename, JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]

end Pair

end RePPL.Ag.Continuous
