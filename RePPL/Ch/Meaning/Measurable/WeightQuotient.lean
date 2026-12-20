module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Surface.Derived.WeightQuotient
public import RePPL.Ch.Meaning.Space.ValueMeasurable
public import RePPL.Ch.Meaning.Measurable.Substitution
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The weight quotient

`Code.weightQuotient t place s` divides one nonnegative weight by another. The
numerator `t` comes where it was built, with the renaming `place` that reads it
in the quotient's context, and the quotient renames it once. The new core
divides only by a positive carrier, so the quotient classifies `s` first:
the positive arm divides at `ℝ≥0`, and the zero arm returns `0`. Each
template that reads a quotient names in its own docstring why it makes no
claim at a zero denominator: there `s` is a density read at a draw, whose zero
set is null under the sampler, or a total mass of zero, where `0` is the zero
law's answer.

Its equation is the clamp of the real quotient, zero where `s` is
(`weightQuotient_eval`), the value the templates read today.
-/

set_option autoImplicit false

namespace RePPL.Ch

open Probability.Real Probability.Real.Construction

theorem Syntax.Core.Code.weightQuotient_pure {source context : Ctx}
    {numerator : Val source (.real .nonneg)} {place : Binding.Renaming source context}
    {denominator : Val context (.real .nonneg)} (numeratorPure : Pure numerator)
    (denominatorPure : Pure denominator) :
    Pure (Syntax.Core.Code.weightQuotient numerator place denominator) := by
  change Syntax.Core.Phrase.admitted _ = true
  have renamed :=
    (numerator.admitted_rename (Binding.Renaming.skip (.real .positive) place)).trans numeratorPure
  simp_all [Syntax.Core.Code.weightQuotient, Syntax.Core.Phrase.admitted, Type.Ty.total]

/-- The quotient is the clamp of the real quotient, which is zero where the
denominator is. The numerator reads the environment through its placement. -/
@[trust_claim] theorem Syntax.Core.Code.weightQuotient_eval {source context : Ctx}
    (numerator : Val source (.real .nonneg)) (place : Binding.Renaming source context)
    (denominator : Val context (.real .nonneg))
    (pure : Pure (Syntax.Core.Code.weightQuotient numerator place denominator))
    (numeratorPure : Pure numerator) (denominatorPure : Pure denominator)
    (environment : Env Carrier.Base.base context) :
    (Syntax.Core.Code.weightQuotient numerator place denominator).eval Carrier.Base.base pure
        environment =
      NNReal.ofReal (Dedekind.div
        (numerator.eval Carrier.Base.base numeratorPure
          (Binding.Renaming.eval Carrier.Base.base place environment)).val
        (denominator.eval Carrier.Base.base denominatorPure environment).val) := by
  revert pure
  unfold Syntax.Core.Code.weightQuotient
  intro pure
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval, Syntax.Core.BinaryOp.eval,
    Syntax.Core.Phrase.eval_rename, Syntax.Core.JDen.comap, Binding.Renaming.eval_skip]
  let bottom := denominator.eval Carrier.Base.base denominatorPure environment
  by_cases positive : Dedekind.lt Dedekind.zero bottom.val
  · have classified : Carrier.Base.base.classify .positive bottom.val =
        .inr ⟨bottom.val, positive⟩ := Carrier.Uniform.toPositive_of_positive positive
    dsimp only [bottom] at classified
    simp only [classified]
    exact (NNReal.ofReal_toReal (NNReal.div
      (numerator.eval Carrier.Base.base numeratorPure
        (Binding.Renaming.eval Carrier.Base.base place environment)) bottom)).symm
  · have classified : Carrier.Base.base.classify .positive bottom.val = .inl () :=
      Carrier.Uniform.toPositive_of_not_positive positive
    have vanishes : bottom.val = Dedekind.zero := by
      rcases Dedekind.lt_trichotomy Dedekind.zero bottom.val with above | equal | below
      · exact absurd above positive
      · exact equal.symm
      · exact absurd bottom.property (Dedekind.not_le_of_lt below)
    dsimp only [bottom] at classified
    simp only [classified]
    dsimp only [bottom] at vanishes
    rw [vanishes, Dedekind.div_zero, NNReal.ofReal_zero]
    exact NNReal.ofRat_zero

namespace Meaning.Measurable.WeightQuotient

/-- The quotient is measurable in its two weights. -/
theorem weightQuotient_measurable {source context : Syntax.Core.Ctx}
    {sourceEnvironment : Carrier.Space.FirstOrderContext source}
    {environment : Carrier.Space.FirstOrderContext context}
    {numerator : Syntax.Core.Val source (.real .nonneg)}
    {denominator : Syntax.Core.Val context (.real .nonneg)}
    {numeratorPure : Syntax.Core.Pure numerator} {denominatorPure : Syntax.Core.Pure denominator}
    (numeratorMeasurable : Space.ValueMeasurable sourceEnvironment (.real .nonneg) numerator
      numeratorPure)
    (place : Syntax.Binding.Renaming source context)
    (denominatorMeasurable : Space.ValueMeasurable environment (.real .nonneg) denominator
      denominatorPure) :
    Space.ValueMeasurable environment (.real .nonneg)
      (Syntax.Core.Code.weightQuotient numerator place denominator)
      (Syntax.Core.Code.weightQuotient_pure numeratorPure denominatorPure) :=
  Space.ValueMeasurable.sumCases .unit (.real .positive)
    (Space.ValueMeasurable.unary (.classify .positive)
      (Space.ValueMeasurable.unary (.widen rfl) denominatorMeasurable))
    (Space.ValueMeasurable.literal _ (.real .nonneg) ⟨0, rfl⟩)
    (Space.ValueMeasurable.binary (.div (d := .nonneg) (e := .positive) rfl)
      (numeratorMeasurable.rename _ (Syntax.Binding.Renaming.skip _ place))
      (Space.ValueMeasurable.var _ .head))

/-- The classified quotient's value: the weight times the density's
reciprocal, zero at a zero density. -/
theorem weightQuotient_value (weight value : NNReal) :
    NNReal.ofReal (Dedekind.div weight.toReal value.toReal) =
      NNReal.mul weight (NNReal.div NNReal.one value) := by
  rw [← NNReal.toReal_div, NNReal.ofReal_toReal]
  apply NNReal.ext
  rw [NNReal.toReal_div, NNReal.toReal_mul, NNReal.toReal_div, NNReal.toReal_one,
    Dedekind.div_eq_mul_inverse, Dedekind.div_eq_mul_inverse, Dedekind.one_mul]

end Meaning.Measurable.WeightQuotient

end RePPL.Ch

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
