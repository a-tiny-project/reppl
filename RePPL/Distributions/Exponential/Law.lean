module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Distributions.Exponential.Code
public import RePPL.Distributions.Categorical.Law
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Safe.Build
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim
meta import RePPL.Ch.Surface

@[expose] public section

/-! # The law of the exponential sampler

The sampler's meaning at a rate is the exponential law there
(`exponential_law`): one uniform draw pushed through the quantile
`-log(1 - u) / rate`, which Probability proves is the Gamma law at shape one
(`uniform01_map_exponentialQuantile`). The proof reads the sampler's own
code: the draw, the library logarithm and the scaled return.

A call `exponential argument` substitutes its argument for the rate
through the surface call. Its first-order kernel is the Gamma law at shape one and
the argument's rate (`exponential_kernel`), read from the law through the
substitution.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Exponential.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Uniform RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open Meaning.Space.Primitive (uniformLaw)
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-- The quantile at a rate, as a quasi-Borel morphism of the uniform draw. -/
noncomputable def quantileValue (rate : base.Refined .positive) :
    QuasiBorel.Hom (Meaning.Space.Types.space (.real .unitInterval))
      (Meaning.Space.Types.space (.real .all)) :=
  QuasiBorel.Hom.ofMeasurable (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
    (Analysis.Gamma.exponentialQuantile_measurable rate.val))

/-- The uniform draw pushed through the quantile at a rate is the exponential
law there. -/
theorem bind_quantile (rate : base.Refined .positive) :
    QuasiBorel.Probability.bind uniformLaw
        (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (quantileValue rate)) =
      Code.value rate := by
  refine (QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
      (FirstOrder.standardBorel (FirstOrder.real .all)) _).symm.trans
    ((congrArg
        (QuasiBorel.Probability.StandardBorel.ofGiry
          (FirstOrder.standardBorel (FirstOrder.real .all)))
        ?_).trans
      (QuasiBorel.Probability.StandardBorel.ofGiry_toGiry
        (FirstOrder.standardBorel (FirstOrder.real .all)) _))
  apply Subtype.ext
  rw [Categorical.Law.toGiry_bind_unit (FirstOrder.standardBorel (FirstOrder.real .unitInterval)),
    Code.value_toGiry]
  show (QuasiBorel.Probability.StandardBorel.toGiry
        (FirstOrder.standardBorel (FirstOrder.real .unitInterval)) uniformLaw).val.map
      _ _ = _
  rw [Meaning.Space.Primitive.uniformLaw_toGiry,
    ← Analysis.Gamma.uniform01_map_exponentialQuantile rate.property, Measure.map_comp]
  rfl

/-! ### The sampler on the new core -/

open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (Region denoteOn)

/-- The real the cast reads after the draw: `1 − u`. -/
@[reducible] ch def remainder (rate : ℝ>0) (u : 𝕀) ⊢ ℝ := 1 - toReal u

/-- The scaled return beneath the cast: `-log r / rate`. -/
@[reducible] ch def quantile (rate : ℝ>0) (u : 𝕀) (r : ℝ>0) ⊢ ℝ := -(log r) / rate

/-- The sampler after its draw: the cast of `1 − u`, then the scaled return. -/
@[reducible] ch def finish (rate : ℝ>0) (u : 𝕀) ⊢ Measure ℝ := do
  let remainder ← (match toPositive? (1 - toReal u) with
    | inl rejected => fail
    | inr positive => lift (pure positive))
  lift (pure (-(log remainder) / rate))

theorem remainder_safe : Safe (Val.classify .positive remainder) Measure.Set.univ := by
  safe

theorem quantile_safe :
    Safe (Phrase.lift (Phrase.ret quantile))
      (Region.extend (Measure.Set.univ : Region [.real .unitInterval, .real .positive])
        (.real .positive)) := by
  safe

/-- The finish is safe everywhere: the cast's operand and the return are pure. -/
theorem finish_safe : Safe finish Measure.Set.univ :=
  Safe.Cast.bind_cast_safe (Val.classify .positive remainder) (.lift (.ret quantile)) remainder_safe
    quantile_safe

/-- After the draw `u`, the finish means the Dirac law of `-log (1 − u) / rate`
where `1 − u` is positive, and the zero law at `u = 1`. -/
theorem finish_apply
    (point : (Meaning.Space.Types.environment [.real .unitInterval, .real .positive]).Carrier) :
    Safe.Meaning.meaning finish finish_safe point =
      match base.classify .positive (Construction.Dedekind.sub
          (Construction.Dedekind.selection.ofRat 1) point.1.val) with
      | .inl _ => QuasiBorel.SFinite.zero _
      | .inr positive =>
          QuasiBorel.SFinite.unit _
            (Carrier.Stock.Real.realLift (Construction.Dedekind.div
              (Construction.Dedekind.neg (Analysis.Logarithm.logIntegral positive.val))
              point.2.1.val)) := by
  have cast := Safe.Cast.bind_cast_get (Val.classify .positive remainder) (.lift (.ret quantile))
    remainder_safe quantile_safe ⟨point, trivial⟩
  simp only [← Safe.meaningOn_eq_get] at cast
  have read : Safe.Meaning.meaning (Val.classify .positive remainder) remainder_safe point =
      base.classify .positive
        (Construction.Dedekind.sub (Construction.Dedekind.selection.ofRat 1) point.1.val) := by
    simp (disch := safe) only [meaning_simps]
    rfl
  rw [show Safe.meaningOn (Val.classify .positive remainder) Measure.Set.univ remainder_safe
        ⟨point, trivial⟩ = _
      from (Safe.Meaning.meaning_apply _ _ _).symm.trans read] at cast
  rw [Safe.Meaning.meaning_apply]
  refine cast.trans ?_
  cases base.classify .positive (Construction.Dedekind.sub
      (Construction.Dedekind.selection.ofRat 1) point.1.val) with
  | inl _ => rfl
  | inr positive =>
      exact (congrArg (fun law => Meaning.Space.Monad.Laws.embed Grade.sfin _ law)
          (Safe.Meaning.meaningOn_eq_meaning (Phrase.lift (Phrase.ret quantile))
            (by safe) quantile_safe _)).trans
        (by simp (disch := safe) only [meaning_simps]; rfl)

open Construction.Dedekind in
/-- Every draw but `u = 1` leaves a positive remainder. -/
theorem remainder_positive (point : UnitInterval) (away : point ≠ unitOne) :
    lt zero (sub (selection.ofRat 1) point.val) := by
  rw [ofRat_one]
  refine sub_positive_iff.mpr (Classical.byContradiction fun above => away (Subtype.ext ?_))
  exact le_antisymm point.property.2 (not_lt_iff_le.mp above)

/-- Off `u = 1`, the finish is the Dirac law at the exponential quantile. -/
theorem finish_quantile (input : (Meaning.Space.Types.environment [.real .positive]).Carrier)
    (point : UnitInterval) (away : point ≠ unitOne) :
    Safe.Meaning.meaning finish finish_safe (point, input) =
      QuasiBorel.SFinite.unit (Meaning.Space.Types.space (.real .all))
        (Carrier.Stock.Real.realLift (Analysis.Gamma.exponentialQuantile input.1.val point)) := by
  rw [finish_apply]
  dsimp only
  rw [toPositive_of_positive (remainder_positive point away)]
  show QuasiBorel.SFinite.unit (Meaning.Space.Types.space (.real .all))
      (Carrier.Stock.Real.realLift (Construction.Dedekind.div
        (Construction.Dedekind.neg (Analysis.Logarithm.logIntegral
          (Construction.Dedekind.sub (Construction.Dedekind.selection.ofRat 1) point.val)))
        input.1.val)) = _
  rw [Construction.Dedekind.ofRat_one]
  rfl

/-- The finish has mass one at every draw but `u = 1`. -/
theorem finish_mass (input : (Meaning.Space.Types.environment [.real .positive]).Carrier)
    (point : UnitInterval) (away : point ≠ unitOne) :
    QuasiBorel.SFinite.mass (Meaning.Space.Types.space (.real .all))
        (Safe.Meaning.meaning finish finish_safe (point, input)) = Real.ENNReal.one := by
  rw [finish_quantile input point away]
  exact QuasiBorel.SFinite.mass_pure _

theorem drawn_safe : Safe (Phrase.bind Uniform finish) Measure.Set.univ :=
  Safe.Meaning.bind_safe Uniform finish (Safe.prim _ Safe.argsNil)
    (Safe.safe_restrict finish (fun _ _ => trivial) finish_safe)

/-- The sampler is safe everywhere: its finish has mass one at every draw but
`u = 1`, which the uniform law does not charge. -/
@[trust_claim] theorem exponential_safe : Safe Code.exponential Measure.Set.univ :=
  Safe.promote_bind_ae Uniform finish (Safe.prim _ Safe.argsNil) finish_safe fun input =>
    (Safe.Promote.uniform_ae_ne input unitOne).mono fun point away => finish_mass input point away

/-- The sampler's meaning at a rate is the exponential law there. -/
@[trust_claim] theorem exponential_law (safe : Safe Code.exponential Measure.Set.univ)
    (input : (Meaning.Space.Types.environment [.real .positive]).Carrier) :
    Safe.Meaning.meaning Code.exponential safe input = Code.value input.1 := by
  apply QuasiBorel.SFinite.ofProbability_injective
  refine (Safe.Promote.promote_apply (Phrase.bind Uniform finish) safe drawn_safe input).trans ?_
  have uniformSafe : Safe (Uniform (context := [.real .positive])) Measure.Set.univ :=
    Safe.prim _ Safe.argsNil
  refine (Safe.Meaning.bind_apply_everywhere Uniform finish drawn_safe uniformSafe finish_safe
      input).trans
    ?_
  rw [Meaning.Space.Monad.Laws.sequence_apply,
    show Safe.Meaning.meaning Uniform uniformSafe input = uniformLaw
      from Safe.Rules.prim_apply .uniform .argsNil uniformSafe Safe.argsNil input,
    ← bind_quantile input.1, QuasiBorel.SFinite.ofProbability_bind]
  have ae := Safe.Promote.uniform_ae_ne input unitOne
  rw [show Safe.Meaning.meaning (Uniform (context := [.real .positive]))
        (Safe.prim .uniform Safe.argsNil) input = uniformLaw
      from Safe.Rules.prim_apply .uniform .argsNil _ Safe.argsNil input] at ae
  refine QuasiBorel.SFinite.concentrated_of_ae _ ae _ _ fun point away => ?_
  show Safe.Meaning.meaning finish finish_safe (point, input) =
    QuasiBorel.SFinite.ofProbability (QuasiBorel.Probability.pure _ (quantileValue input.1 point))
  rw [finish_quantile input point away, QuasiBorel.SFinite.ofProbability_pure]
  rfl

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- Each entry of a call's substitution is pure where the argument is. -/
theorem callSubstitution_pure {argument : context ⊢ ℝ>0} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [.real .positive] ty),
      Pure
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
  | _, .head => pure

/-- The sampler's own context, the rate alone. -/
theorem rateEnvironment : FirstOrderContext [.real .positive] := ⟨.real .positive, True.intro⟩

/-- Each entry of a call's substitution is safe everywhere where the argument
is. -/
theorem callSubstitution_safe {argument : context ⊢ ℝ>0}
    (argumentSafe : Safe argument Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [.real .positive] ty),
      Safe
        ((RePPL.Ch.Syntax.Binding.Assignment.cons argument
            RePPL.Ch.Syntax.Binding.Assignment.nil).substitution
          boundVar)
        Measure.Set.univ
  | _, .head => argumentSafe

/-- Every safe reading of the new-core sampler draws the exponential law at its
rate. -/
theorem exponential_kernel_self
    (meaning : Safe.FirstOrder.FirstOrderInterpretation rateEnvironment (.real .all)
      Code.exponential)
    (input : Env base [.real .positive]) :
    meaning.kernel input =
      (Analysis.Gamma.law Construction.Dedekind.one input.1.val).map Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq, exponential_law meaning.safe]
  exact Code.value_toGiry _

/-- A new-core call's first-order kernel is the Gamma law at shape one and the
argument's rate. -/
@[trust_claim] theorem exponential_kernel {environment : FirstOrderContext context}
    {argument : context ⊢ ℝ>0} (pure : Pure argument)
    (argumentSafe : Safe argument Measure.Set.univ)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (ch% Code.exponential argument : Code context .prob (.real .all)))
    (input : Env base context) :
    meaning.kernel input =
      (Analysis.Gamma.law Construction.Dedekind.one (argument.eval base pure input).val).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  let source : Safe.FirstOrder.FirstOrderInterpretation rateEnvironment (.real .all)
      Code.exponential := ⟨exponential_safe⟩
  let called : Safe.FirstOrder.FirstOrderInterpretation environment (.real .all)
      (Code.exponential.subst (RePPL.Ch.Syntax.Binding.Assignment.cons argument
        RePPL.Ch.Syntax.Binding.Assignment.nil).substitution) := ⟨meaning.safe⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_congr meaning called rfl,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply called source
      (callSubstitution_pure pure) (callSubstitution_safe argumentSafe),
    exponential_kernel_self]
  rfl

end Call

end RePPL.Distributions.Exponential.Law
