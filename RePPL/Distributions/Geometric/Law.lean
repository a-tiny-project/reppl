import RePPL.Distributions.Geometric.Code
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ch.Semantics.Build
import RePPL.Ag.Continuous.Registry
import Problib.Measure.Kernel.Product.Transport
import Trust.Claim

/-! # The law of the geometric sampler

The sampler's meaning at a success probability `p` is Problib's geometric law
there (`geometric_law`). The proof reads the sampler's own code: one uniform
draw pushed through `natFloor(log1p(-u) / log1p(-p))`, which is
`natFloor(log(1 - u) / log(1 - p))` (`interpret_finish`).

- At `0 < p < 1` the quotient is the exponential quantile at rate
  `-log(1 - p)`, so the uniform law pushed through it is the exponential law
  (`uniform01_map_exponentialQuantile`), and `natFloor` is a floor, so the law
  of the count is the geometric law (`exponential_map_floor`).
- At `p = 1` and at `p = 0` the logarithm of `1 - p` is zero, the quotient is
  zero and the count is zero, which is `law_one` and `law_of_nonpositive`.

A call `geometric argument` substitutes any pure value for `p`
(`callSubstitution`). Its first-order kernel is the geometric law at the
argument's value (`geometric_kernel`), and `kernel` is that law as a kernel of
`p`. `call_kernel_precomp` registers a call's kernel under `@[church]`, so
`derive`'s replay keeps a call as a built kernel.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Geometric

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable uniformLaw FirstOrderInterpretation)
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Logarithm

/-- The sampler after its draw: the floor of `log1p(-u) / log1p(-p)`. -/
@[reducible] ch def finish (p : 𝕀) (u : 𝕀) ⊢ Prob ℕ := do
  return natFloor (log1p (-toReal u) / log1p (-toReal p))

/-- The sampler draws, then finishes. -/
theorem geometric_eq : geometric = .bind Uniform finish :=
  rfl

/-- The continuation has a meaning: each of its parts is pure. -/
theorem finish_interpretable : Interpretable finish := by
  repeat' first | exact True.intro | refine And.intro ?_ ?_

/-- The sampler has a meaning: it is loop-free and never normalizes. -/
@[trust_claim] theorem geometric_interpretable : Interpretable geometric :=
  ⟨trivial, finish_interpretable⟩

/-- The count the sampler returns at a success probability and a uniform draw. -/
noncomputable def countValue (success point : UnitInterval) : Nat :=
  natFloor (div (logIntegral (sub one point.val)) (logIntegral (sub one success.val)))

theorem countValue_measurable (success : UnitInterval) :
    MeasurableMap unitBorel (Space.discrete Nat) (countValue success) :=
  MeasurableMap.comp natFloor_measurable
    (measurable_div (MeasurableMap.comp log_measurable
        (measurable_sub (MeasurableMap.constant _ borel one) unitInclusion_measurable))
      (MeasurableMap.constant _ borel _))

/-- After the draw, the sampler returns the count at the draw. -/
theorem interpret_finish (interpretable : Interpretable finish)
    (input : (HigherOrder.environment [.unitInterval]).Carrier)
    (point : (HigherOrder.space .unitInterval).Carrier) :
    interpret finish interpretable (point, input) =
      HigherOrder.Laws.unit .prob (HigherOrder.space .nat) (countValue input.1 point) := by
  show HigherOrder.Laws.unit .prob (HigherOrder.space .nat)
      (natFloor (div
        (logIntegral (Problib.Real.Construction.Dedekind.add (selection.ofRat 1)
          (Problib.Real.Construction.Dedekind.neg point.val)))
        (logIntegral (Problib.Real.Construction.Dedekind.add (selection.ofRat 1)
          (Problib.Real.Construction.Dedekind.neg input.1.val))))) = _
  rw [ofRat_one, ← Problib.Real.Construction.Dedekind.sub_eq_add_neg one point.val,
    ← Problib.Real.Construction.Dedekind.sub_eq_add_neg one input.1.val]
  rfl

/-- `natFloor` is a floor on the naturals. -/
theorem natFloor_isFloor : Problib.Analysis.Count.Geometric.IsFloor natFloor :=
  fun value count => natFloor_eq_iff value count

/-- The uniform law pushed to the constant zero is the Dirac law at zero. -/
private theorem uniform01_map_zero (measurable : MeasurableMap unitBorel (Space.discrete Nat)
    (fun _ : UnitInterval => 0)) :
    uniform01.map (fun _ => 0) measurable = Measure.dirac _ 0 := by
  apply Problib.Analysis.Count.ext_singleton
  intro count
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _)]
  by_cases zero : count = 0
  · subst zero
    rw [Measure.dirac_apply_of_mem (Space.discrete Nat) 0 (set := fun value => value = 0)
      (Space.discrete_measurable _) rfl]
    have full : Set.preimage (fun _ : UnitInterval => 0) (fun value : Nat => value = 0) =
        Set.univ := Set.ext fun _ => ⟨fun _ => trivial, fun _ => rfl⟩
    rw [full, uniform01_univ]
  · rw [Measure.dirac_apply_of_not_mem (Space.discrete Nat) 0
      (set := fun value => value = count) (Space.discrete_measurable _)
      (fun equal => zero equal.symm)]
    have empty : Set.preimage (fun _ : UnitInterval => 0) (fun value : Nat => value = count) =
        Set.empty := Set.ext fun _ => ⟨fun equal => zero equal.symm, fun member => member.elim⟩
    rw [empty, Measure.empty_apply]

/-- Where the logarithm of `1 - p` is zero, every draw counts zero. -/
private theorem countValue_degenerate {success : UnitInterval}
    (vanishing : logIntegral (sub one success.val) = zero) :
    countValue success = fun _ => 0 := by
  funext point
  unfold countValue
  rw [vanishing, div_zero, ← ofRat_zero, natFloor_ofRat]
  rfl

/-- The count at a success probability, as a quasi-Borel morphism of the
uniform draw. -/
noncomputable def countHom (success : UnitInterval) :
    QuasiBorel.Hom (HigherOrder.space .unitInterval) (HigherOrder.space .nat) :=
  QuasiBorel.Hom.ofMeasurable (countValue_measurable success)

/-- The uniform law pushed through the count is the geometric law. -/
@[trust_claim] theorem uniform01_map_countValue (success : UnitInterval) :
    uniform01.map (countValue success) (countValue_measurable success) =
      Problib.Analysis.Count.Geometric.law success.val := by
  by_cases positive : lt zero success.val
  · by_cases belowOne : lt success.val one
    · have quotient : countValue success = fun point =>
          natFloor (Analysis.Gamma.exponentialQuantile
            (Problib.Analysis.Count.Geometric.rate success.val) point) := by
        funext point
        unfold countValue Analysis.Gamma.exponentialQuantile Problib.Analysis.Count.Geometric.rate
        rw [div_eq_mul_inverse, div_eq_mul_inverse, inverse_neg, neg_mul_neg]
      rw [Measure.map_congr_function uniform01 (countValue_measurable success)
          (MeasurableMap.comp natFloor_measurable (Analysis.Gamma.exponentialQuantile_measurable _))
          quotient,
        ← Measure.map_comp uniform01 _ _ (Analysis.Gamma.exponentialQuantile_measurable _)
          natFloor_measurable,
        Analysis.Gamma.uniform01_map_exponentialQuantile
          (Problib.Analysis.Count.Geometric.rate_positive positive belowOne)]
      exact Problib.Analysis.Count.Geometric.exponential_map_floor positive belowOne
        natFloor_isFloor natFloor_measurable
    · have unit : success.val = one :=
        le_antisymm success.property.2 (not_lt_iff_le.mp belowOne)
      have vanishing : logIntegral (sub one success.val) = zero := by
        rw [unit, sub_self]
        exact log_of_nonpositive _ (le_refl zero)
      rw [Measure.map_congr_function uniform01 (countValue_measurable success)
          (MeasurableMap.constant _ _ 0) (countValue_degenerate vanishing),
        uniform01_map_zero, unit, Problib.Analysis.Count.Geometric.law_one]
  · have origin : success.val = zero :=
      le_antisymm (not_lt_iff_le.mp positive) success.property.1
    have vanishing : logIntegral (sub one success.val) = zero := by
      rw [origin, sub_zero]
      exact log_one
    rw [Measure.map_congr_function uniform01 (countValue_measurable success)
        (MeasurableMap.constant _ _ 0) (countValue_degenerate vanishing),
      uniform01_map_zero, Problib.Analysis.Count.Geometric.law_of_nonpositive positive]

/-- The sampler's meaning at a success probability is the geometric law there. -/
@[trust_claim] theorem geometric_law (interpretable : Interpretable geometric)
    (input : (HigherOrder.environment [.unitInterval]).Carrier) :
    (QuasiBorel.Probability.StandardBorel.toGiry (FirstOrder.standardBorel FirstOrder.nat)
      (interpret geometric interpretable input)).val =
      Problib.Analysis.Count.Geometric.law input.1.val := by
  have outer : interpret geometric interpretable input =
      QuasiBorel.Probability.bind uniformLaw
        (QuasiBorel.Hom.comp (QuasiBorel.Probability.unit _) (countHom input.1)) := by
    refine (HigherOrder.interpret_bind_apply (left := .prob) (right := .prob) Uniform finish
      interpretable input).trans ?_
    refine congrArg (QuasiBorel.Probability.bind uniformLaw) (QuasiBorel.Hom.ext fun point => ?_)
    exact interpret_finish (And.right interpretable) input point
  rw [outer, Categorical.toGiry_bind_unit (FirstOrder.standardBorel FirstOrder.unitInterval)
    (FirstOrder.standardBorel FirstOrder.nat)]
  show (QuasiBorel.Probability.StandardBorel.toGiry
    (FirstOrder.standardBorel FirstOrder.unitInterval) uniformLaw).val.map _ _ = _
  rw [HigherOrder.uniformLaw_toGiry]
  exact uniform01_map_countValue input.1

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- The substitution a call `geometric argument` elaborates to. -/
abbrev callSubstitution (argument : context ⊢ 𝕀) : Substitution [.unitInterval] context :=
  Substitution.comp (Substitution.lift Surface.closedSubstitution) (Substitution.single argument)

/-- A draw of a geometric count at a success probability. -/
abbrev call (argument : context ⊢ 𝕀) : Code context .prob .nat :=
  geometric.subst (callSubstitution argument)

/-- Each entry of a call's substitution is pure where the argument is. -/
theorem callSubstitution_pure {argument : context ⊢ 𝕀} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [.unitInterval] ty), Pure (callSubstitution argument boundVar)
  | _, .head => pure

/-- The sampler's own context, the success probability alone. -/
theorem successEnvironment : FirstOrderContext [.unitInterval] := ⟨.unitInterval, True.intro⟩

/-- The sampler's first-order kernel at its own success probability. -/
theorem geometric_kernel_self (meaning : FirstOrderInterpretation successEnvironment .nat geometric)
    (input : Env base [.unitInterval]) :
    meaning.kernel input = Problib.Analysis.Count.Geometric.law input.1.val := by
  rw [FirstOrderInterpretation.kernel_apply, HigherOrder.lawMeasure_eq]
  exact geometric_law meaning.interpretable _

/-- A call's first-order kernel is the geometric law at the argument's value. -/
@[trust_claim] theorem geometric_kernel {environment : FirstOrderContext context}
    {argument : context ⊢ 𝕀} (pure : Pure argument)
    (meaning : FirstOrderInterpretation environment .nat (call argument))
    (input : Env base context) :
    meaning.kernel input =
      Problib.Analysis.Count.Geometric.law (argument.eval base pure input).val := by
  let source : FirstOrderInterpretation successEnvironment .nat geometric :=
    ⟨geometric_interpretable⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source (callSubstitution_pure pure),
    geometric_kernel_self]
  rfl

/-- The success probability placed in the sampler's context. -/
theorem enter_measurable :
    MeasurableMap FirstOrder.unitInterval.space successEnvironment.space
      (fun success => (success, ())) :=
  Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ())

/-- The geometric law as a kernel of the success probability. -/
@[trust_claim] noncomputable def kernel :
    Kernel FirstOrder.unitInterval.space (Space.discrete Nat) :=
  (FirstOrderInterpretation.kernel
      (⟨geometric_interpretable⟩ : FirstOrderInterpretation successEnvironment .nat geometric)).precomp
    _ enter_measurable

@[trust_claim] theorem kernel_apply (success : base.unitInterval) :
    kernel success = Problib.Analysis.Count.Geometric.law success.val := by
  unfold kernel
  rw [Kernel.precomp_apply]
  exact geometric_kernel_self _ (success, ())

/-- A call's first-order kernel is `kernel` precomposed with the argument. Its
`@[church]` registration keys a law at `call`, so `derive`'s replay keeps a
call's subprogram as a built kernel rather than unfolding `geometric`. -/
@[church, trust_claim] theorem call_kernel_precomp {environment : FirstOrderContext context}
    {argument : context ⊢ 𝕀} (evidence : ValueEvidence environment .unitInterval argument)
    (meaning : FirstOrderInterpretation environment .nat (call argument)) :
    meaning.kernel = kernel.precomp _ evidence.measurable := by
  refine Kernel.ext fun input => ?_
  rw [geometric_kernel evidence.pure, Kernel.precomp_apply, kernel_apply]

end Call

end RePPL.Distributions.Geometric
