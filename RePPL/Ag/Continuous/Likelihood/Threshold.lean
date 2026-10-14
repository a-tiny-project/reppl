import RePPL.Ag.Continuous.Likelihood
import Trust.Claim

/-! Mass below a threshold on a uniform draw.

A likelihood that tests a uniform draw against a threshold, `if draw < upper
then a else b`, need not be positive at every draw: with `b` zero it is
positive only below `upper`, and `condition_normalizable` cannot read it. The
draws below `upper` carry the uniform prior's mass `upper`, so
`ChargedRegion.uniformBelow` makes them the charged region, on which the
likelihood is positive where `a` is. The threshold is a function of the input
and its positivity is a premise, so a zero threshold leaves no region. Mass is
never inferred from positivity at a draw.

Positivity on the region is shown at the likelihood's shape: at the threshold
test (`ite_below`), at a branch whose range starts above zero
(`zero_lt_ofRange`, `nnreal_zero_lt_ofRange`), through the clamp `toNNReal`
(`toNNReal_zero_lt`), and through `nnrealToReal` clamped back
(`clamped_zero_lt`).
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Ch Ch.Semantics

variable {context : Ctx}

/-- The draws below `upper` carry the uniform prior's mass `upper`, so a
likelihood positive there leaves positive evidence. -/
@[trust_claim] def ChargedRegion.uniformBelow {environment : FirstOrderContext context}
    {result : FirstOrder .unitInterval}
    (prior : HigherOrder.FirstOrderInterpretation environment result Uniform)
    {likelihood : (context, 𝕀) ⊢ ℝ≥0} {pure : Pure likelihood}
    (upper : Env base context → UnitInterval)
    (charged : ∀ input, lt zero (upper input).val)
    (positive : ∀ input (sampled : UnitInterval), lt sampled.val (upper input).val →
      NNReal.lt NNReal.zero (likelihood.eval base pure (sampled, input))) :
    ChargedRegion prior likelihood pure where
  region input (sampled : UnitInterval) := lt sampled.val (upper input).val
  charged input := by
    show ENNReal.lt ENNReal.zero
      (prior.kernel input (fun sampled : UnitInterval => lt sampled.val (upper input).val))
    rw [HigherOrder.FirstOrderInterpretation.kernel_uniform_apply, uniform01_strict_initial]
    exact ENNReal.zero_lt_iff_ne_zero.mpr fun vanishes =>
      (charged input).2 (ENNReal.ofReal_eq_zero_iff.mp vanishes)
  positive := positive

/-- A rational lower bound above zero makes a real positive. The order is the
rationals', carried into the reals by `ofRat_lt_iff`. -/
@[trust_claim] theorem zero_lt_of_low {value : selection.Carrier} {low : Rat}
    (bound : le (selection.ofRat low) value) (positive : 0 < low) : lt zero value := by
  have strict := (ofRat_lt_iff 0 low).mpr positive
  rw [ofRat_zero] at strict
  exact ⟨le_trans strict.1 bound, fun below => strict.2 (le_trans bound below)⟩

/-- A threshold literal above zero is positive as a real: the literal is a
rational, and the order is the rationals'. -/
@[trust_claim] theorem intervalLiteral_positive (literal : IntervalLiteral)
    (positive : 0 < literal.value.val) : lt zero (Ch.Semantics.intervalLiteral literal).val := by
  show lt zero (selection.ofRat literal.value.val)
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 _).mpr positive

/-- A real value whose range starts above zero is positive everywhere. -/
@[trust_claim] theorem zero_lt_ofRange {Γ : Ctx} {value : Γ ⊢ ℝ} (pure : Pure value)
    {range : Range} (known : rangeOf value (Box.unknown _) = some range)
    (positive : 0 < range.low) (environment : Env base Γ) :
    lt zero (value.eval base pure environment) :=
  zero_lt_of_low (rangeOf_sound value pure (Box.unknown _) environment
    (Box.unknown_holds _ _) range known).1 positive

/-- A nonnegative value whose range starts above zero is positive everywhere. -/
@[trust_claim] theorem nnreal_zero_lt_ofRange {Γ : Ctx} {value : Γ ⊢ ℝ≥0} (pure : Pure value)
    {range : Range} (known : rangeOf value (Box.unknown _) = some range)
    (positive : 0 < range.low) (environment : Env base Γ) :
    NNReal.lt NNReal.zero (value.eval base pure environment) :=
  zero_lt_of_low (rangeOf_sound value pure (Box.unknown _) environment
    (Box.unknown_holds _ _) range known).1 positive

/-- A positive real, clamped, stays positive. -/
@[trust_claim] theorem toNNReal_zero_lt {Γ : Ctx} {value : Γ ⊢ ℝ} {pure : Pure value}
    {environment : Env base Γ} (positive : lt zero (value.eval base pure environment)) :
    NNReal.lt NNReal.zero ((Val.toNNReal value).eval base pure environment) :=
  (NNReal.zero_lt_iff_ne_zero _).mpr fun vanishes =>
    positive.2 (NNReal.ofReal_eq_zero_iff.mp vanishes)

/-- A positive nonnegative value, read as a real and clamped back, stays
positive. -/
@[trust_claim] theorem clamped_zero_lt {Γ : Ctx} {value : Γ ⊢ ℝ≥0} {pure : Pure value}
    {environment : Env base Γ}
    (positive : NNReal.lt NNReal.zero (value.eval base pure environment)) :
    NNReal.lt NNReal.zero
      ((Val.toNNReal (Val.nnrealToReal value)).eval base pure environment) := by
  rw [toNNReal_nnrealToReal_eval value pure environment]
  exact positive

/-- A threshold test on the draw takes its first branch below the threshold:
where the condition reads the draw's indicator below `upper`, the test holds
what its first branch holds everywhere. -/
@[trust_claim] theorem ite_below {ty : Ty} {condition : (context, 𝕀) ⊢ 𝔹}
    {left right : (context, 𝕀) ⊢ ty} (pure : Pure (Phrase.ite condition left right))
    (conditionPure : Pure condition) (leftPure : Pure left)
    (upper : Env base context → UnitInterval)
    (reads : ∀ input sampled, condition.eval base conditionPure (sampled, input) =
      unitThreshold (upper input) sampled)
    (holds : ty.denote base → Prop)
    (leftHolds : ∀ environment, holds (left.eval base leftPure environment))
    (input : Env base context) (sampled : UnitInterval) (below : lt sampled.val (upper input).val) :
    holds ((Phrase.ite condition left right).eval base pure (sampled, input)) := by
  have taken : condition.eval base conditionPure (sampled, input) = true :=
    (reads input sampled).trans (@decide_eq_true _ (Classical.propDecidable _) below)
  simp only [Phrase.eval, taken]
  exact leftHolds _

end RePPL.Ag.Continuous
