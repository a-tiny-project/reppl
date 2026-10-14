import RePPL.Distributions.Exponential.Code
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.HigherOrder.Conservativity
import Trust.Claim

/-! # The law of the exponential sampler

The sampler's meaning at a rate is the exponential law there
(`exponential_law`): one uniform draw pushed through the quantile
`-log(1 - u) / rate`, which Problib proves is the Gamma law at shape one
(`uniform01_map_exponentialQuantile`). The proof reads the sampler's own
code: the draw, the library logarithm and the scaled return.

A call `exponential argument` substitutes its argument for the rate
(`callSubstitution`). Its first-order kernel is the Gamma law at shape one and
the argument's rate (`exponential_kernel`), read from the law through the
substitution.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Exponential

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable uniformLaw FirstOrderInterpretation)
open Problib Problib.Measure Problib.Measure.Real Problib.Real

/-- The sampler after its draw: the library logarithm of `1 - u`, then the
scaled return. -/
@[reducible] ch def finish (rate : ℝ>0) (u : 𝕀) ⊢ Prob ℝ := do
  let l ← log (1 - toReal u)
  return -l / rate

/-- The sampler draws, then finishes. -/
theorem exponential_eq : exponential = .bind Uniform finish :=
  rfl

/-- The continuation has a meaning: both of its parts are pure. -/
theorem finish_interpretable : Interpretable finish :=
  ⟨HigherOrder.Interpretable.of_pure (phrase := (.realSub (.real 1) (.intervalToReal (.var .head)) :
      Val [.unitInterval, .positive] .real)) rfl,
    HigherOrder.Interpretable.of_pure (phrase := (.realDivPositive (.realNeg (.var .head))
      (.var (.tail (.tail .head))) : Val [.real, .unitInterval, .positive] .real)) rfl⟩

/-- The sampler has a meaning: it is loop-free and never normalizes. -/
@[trust_claim] theorem exponential_interpretable : Interpretable exponential :=
  ⟨trivial, finish_interpretable⟩

/-- The quantile at a rate, as a quasi-Borel morphism of the uniform draw. -/
noncomputable def quantileValue (rate : base.positive) :
    QuasiBorel.Hom (HigherOrder.space .unitInterval) (HigherOrder.space .real) :=
  QuasiBorel.Hom.ofMeasurable (Analysis.Gamma.exponentialQuantile_measurable rate.val)

/-- After the draw, the sampler returns the exponential quantile of it. -/
theorem interpret_finish (interpretable : Interpretable finish)
    (input : (HigherOrder.environment [.positive]).Carrier)
    (point : (HigherOrder.space .unitInterval).Carrier) :
    interpret finish interpretable (point, input) =
      HigherOrder.Laws.unit .prob (HigherOrder.space .real)
        (Analysis.Gamma.exponentialQuantile input.1.val point) := by
  rw [HigherOrder.interpret_bind_apply]
  refine (HigherOrder.Laws.pure_bind .prob _ _).trans ?_
  show HigherOrder.Laws.unit .prob (HigherOrder.space .real)
      (Construction.Dedekind.div (Construction.Dedekind.neg (realFunction .log
        (Construction.Dedekind.sub (Construction.Dedekind.selection.ofRat 1) point.val)))
        input.1.val) = _
  rw [Construction.Dedekind.ofRat_one]
  rfl

/-- The sampler's meaning at a rate is the exponential law there. -/
@[trust_claim] theorem exponential_law (interpretable : Interpretable exponential)
    (input : (HigherOrder.environment [.positive]).Carrier) :
    interpret exponential interpretable input = value input.1 := by
  have outer : interpret exponential interpretable input =
      QuasiBorel.Probability.bind uniformLaw
        (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (quantileValue input.1)) := by
    refine (HigherOrder.interpret_bind_apply (left := .prob) (right := .prob) Uniform finish
      interpretable input).trans ?_
    refine congrArg (QuasiBorel.Probability.bind uniformLaw) (QuasiBorel.Hom.ext fun point => ?_)
    exact interpret_finish (And.right interpretable) input point
  refine outer.trans ?_
  refine (QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
      (FirstOrder.standardBorel FirstOrder.real) _).symm.trans
    ((congrArg (QuasiBorel.Probability.StandardBorel.ofGiry
      (FirstOrder.standardBorel FirstOrder.real)) ?_).trans
    (QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
      (FirstOrder.standardBorel FirstOrder.real) _))
  apply Subtype.ext
  rw [Categorical.toGiry_bind_unit (FirstOrder.standardBorel FirstOrder.unitInterval), value_toGiry]
  show (QuasiBorel.Probability.StandardBorel.toGiry
    (FirstOrder.standardBorel FirstOrder.unitInterval) uniformLaw).val.map _ _ = _
  rw [HigherOrder.uniformLaw_toGiry]
  exact Analysis.Gamma.uniform01_map_exponentialQuantile input.1.property

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution a call `exponential argument` elaborates to. -/
abbrev callSubstitution (argument : context ⊢ ℝ>0) : Substitution [.positive] context :=
  Substitution.comp (Substitution.lift Surface.closedSubstitution) (Substitution.single argument)

/-- Each entry of a call's substitution is pure where the argument is. -/
theorem callSubstitution_pure {argument : context ⊢ ℝ>0} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [.positive] ty), Pure (callSubstitution argument boundVar)
  | _, .head => pure

/-- The sampler's own context, the rate alone. -/
theorem rateEnvironment : FirstOrderContext [.positive] := ⟨.positive, True.intro⟩

/-- A call's first-order kernel is the Gamma law at shape one and the
argument's rate. -/
@[trust_claim] theorem exponential_kernel {environment : FirstOrderContext context}
    {argument : context ⊢ ℝ>0} (pure : Pure argument)
    (meaning : FirstOrderInterpretation environment .real (exponential.subst (callSubstitution argument)))
    (input : Env base context) :
    meaning.kernel input =
      Analysis.Gamma.law Construction.Dedekind.one (argument.eval base pure input).val := by
  let source : FirstOrderInterpretation rateEnvironment .real exponential :=
    ⟨exponential_interpretable⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source (callSubstitution_pure pure),
    FirstOrderInterpretation.kernel_apply, HigherOrder.lawMeasure_eq,
    exponential_law exponential_interpretable]
  exact value_toGiry _

end Call

end RePPL.Distributions.Exponential
