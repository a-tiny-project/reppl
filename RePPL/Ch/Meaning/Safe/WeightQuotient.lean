module

public import RePPL.Ch.Meaning.Measurable.WeightQuotient
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.WeightQuotient

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability Probability.Real Probability.Real.Construction

@[trust_claim] theorem safe {sourceCtx targetCtx : Ctx}
    {numerator : Val sourceCtx (.real .nonneg)} {place : Renaming sourceCtx targetCtx}
    {denominator : Val targetCtx (.real .nonneg)}
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ) :
    Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ :=
  Safe.valueSumCases
    (Safe.unary (.classify .positive) (Safe.unary (.widen rfl) denSafe))
    (Safe.literal _ _)
    (Safe.binary (.div (d := .nonneg) (e := .positive) rfl)
      (Safe.rename numerator (Renaming.skip (.real .positive) place) numSafe)
      (Safe.var .head))

@[trust_claim] theorem meaning_div {sourceCtx targetCtx : Ctx}
    (numerator : Val sourceCtx (.real .nonneg)) (place : Renaming sourceCtx targetCtx)
    (denominator : Val targetCtx (.real .nonneg))
    (safe : Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ)
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ)
    (input : (environment targetCtx).Carrier) (sourceInput : (environment sourceCtx).Carrier)
    (agree : ∀ {argTy : Ty} (boundVar : Var sourceCtx argTy),
      lookup (place boundVar) input = lookup boundVar sourceInput) :
    meaning (Code.weightQuotient numerator place denominator) safe input =
      NNReal.div (meaning numerator numSafe sourceInput) (meaning denominator denSafe input) := by
  let zeroLit : (LiteralForm.real (place := .top) .nonneg).Carrier := ⟨0, by decide⟩
  let scrutineeSafe : Safe (Phrase.unary (.classify .positive)
      (Phrase.unary (.widen (d := .nonneg) (e := .all) rfl) denominator)) Measure.Set.univ :=
    Safe.unary (.classify .positive) (Safe.unary (.widen rfl) denSafe)
  let zeroSafe : Safe (Phrase.literal (LiteralForm.real .nonneg) zeroLit :
      Val (.unit :: targetCtx) (.real .nonneg)) Measure.Set.univ :=
    Safe.literal _ _
  let posSafe := Safe.binary (.div (d := .nonneg) (e := .positive) rfl)
    (Safe.rename numerator (Renaming.skip (.real .positive) place) numSafe)
    (Safe.var .head)
  have step := Safe.Values.valueSumCases_apply _ _ _ safe scrutineeSafe zeroSafe posSafe input
  rw [Ch.Meaning.Space.Operations.sumCases_apply] at step
  refine step.trans ?_
  rw [Safe.Values.unary_apply _ _ scrutineeSafe (Safe.unary (.widen rfl) denSafe),
    Safe.Values.unary_apply _ _ (Safe.unary (.widen rfl) denSafe) denSafe]
  let bottom : NNReal := meaning denominator denSafe input
  by_cases positive : Dedekind.lt Dedekind.zero bottom.val
  · have classified : Ch.Meaning.Space.Operations.unaryValue (.classify .positive)
        (Ch.Meaning.Space.Operations.unaryValue (.widen (d := .nonneg) (e := .all) rfl)
          (meaning denominator denSafe input)) =
        Sum.inr ⟨bottom.val, positive⟩ :=
      Carrier.Uniform.toPositive_of_positive positive
    rw [classified]
    dsimp only
    rw [Safe.Values.binary_apply _ _ _ posSafe
        (Safe.rename numerator (Renaming.skip (.real .positive) place) numSafe)
        (Safe.var .head), Safe.Values.var_apply]
    have placed : meaning (numerator.rename (Renaming.skip (.real .positive) place))
        (Safe.rename numerator (Renaming.skip (.real .positive) place) numSafe)
        (⟨bottom.val, positive⟩, input) =
        meaning numerator numSafe sourceInput :=
      rename_at numerator numSafe (Renaming.skip (.real .positive) place) _ _ _ fun boundVar =>
        agree boundVar
    rw [placed]
    rfl
  · have classified : Ch.Meaning.Space.Operations.unaryValue (.classify .positive)
        (Ch.Meaning.Space.Operations.unaryValue (.widen (d := .nonneg) (e := .all) rfl)
          (meaning denominator denSafe input)) =
        Sum.inl () :=
      Carrier.Uniform.toPositive_of_not_positive positive
    have vanishes : bottom.val = Dedekind.zero := by
      rcases Dedekind.lt_trichotomy Dedekind.zero bottom.val with above | equal | below
      · exact absurd above positive
      · exact equal.symm
      · exact absurd bottom.property (Dedekind.not_le_of_lt below)
    rw [classified]
    dsimp only
    rw [Safe.Rules.literal_apply]
    have lhsZero :
        Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := .top) .nonneg) zeroLit =
          NNReal.zero :=
      NNReal.ofRat_zero
    have bottomZero : meaning denominator denSafe input = NNReal.zero := NNReal.ext vanishes
    rw [lhsZero, bottomZero]
    apply NNReal.ext
    rw [NNReal.toReal_div, NNReal.toReal_zero, Dedekind.div_zero]

@[trust_claim] theorem meaning_mul {sourceCtx targetCtx : Ctx}
    (numerator : Val sourceCtx (.real .nonneg)) (place : Renaming sourceCtx targetCtx)
    (denominator : Val targetCtx (.real .nonneg))
    (safe : Safe (Code.weightQuotient numerator place denominator) Measure.Set.univ)
    (numSafe : Safe numerator Measure.Set.univ) (denSafe : Safe denominator Measure.Set.univ)
    (input : (environment targetCtx).Carrier) (sourceInput : (environment sourceCtx).Carrier)
    (agree : ∀ {argTy : Ty} (boundVar : Var sourceCtx argTy),
      lookup (place boundVar) input = lookup boundVar sourceInput) :
    meaning (Code.weightQuotient numerator place denominator) safe input =
      NNReal.mul (meaning numerator numSafe sourceInput)
        (NNReal.div NNReal.one (meaning denominator denSafe input)) := by
  rw [meaning_div numerator place denominator safe numSafe denSafe input sourceInput agree,
    ← Measurable.WeightQuotient.weightQuotient_value, ← NNReal.toReal_div, NNReal.ofReal_toReal]

end RePPL.Ch.Meaning.Safe.WeightQuotient
