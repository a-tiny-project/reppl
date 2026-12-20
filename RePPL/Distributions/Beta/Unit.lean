module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Distributions.Beta.Law
public import Probability.Analysis.Beta.Moments
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Beta sampler on the unit interval

`beta first second` is the Beta draw read as a probability: the positive
draw of `Code.gammaRatio` followed by `unitOf`, which keeps a draw inside `[0, 1]`
and reads anything above one as zero. A draw can then feed a coin,
`θ ← beta a b; z ← bernoulli θ`.

The Beta law gives `[0, 1]` all its mass, so the conversion never fires off
its domain: the kernel is Probability's Beta law carried to the unit interval
along `unitInclusion` (`beta_kernel_raw`), with no clamp left in the law.
A call `beta first second` substitutes as a Gamma call does, and its kernel
is `unitKernel` at the call's shapes (`beta_kernel`).
-/

set_option autoImplicit false

namespace RePPL.Distributions.Beta.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- A positive real as a probability: itself inside `[0, 1]`, zero above one. -/
abbrev unitOf {context : Ctx} (value : Val context (.real .positive)) :
    Val context (.real .unitInterval) :=
  ch% match toUnitInterval? value with
    | inl _ => (0 : 𝕀)
    | inr u => u

/-- Draws a random probability in `[0, 1]` (`𝕀`) from a Beta distribution with
positive pseudo-count shapes `first` and `second`, suitable for passing directly
to `bernoulli` or `geometric` as a prior over an unknown success probability.

Converts the positive-real `Code.gammaRatio` draw into `UnitInterval` via
`unitOf`, which is an identity almost surely because the Beta law assigns zero
mass outside `(0, 1)`. -/
def beta : Code [.real .positive, .real .positive] .prob (.real .unitInterval) :=
  ch% do
    let draw ← Code.gammaRatio
    return unitOf draw

/-- The unit interval inside the line. -/
noncomputable abbrev unitInclusion :
    MeasurableEmbedding (Syntax.FirstOrder.real .unitInterval).space borel :=
  MeasurableEmbedding.subtype unitSet (measurable_icc zero one)

@[simp] theorem unitInclusion_function (point : base.Refined .unitInterval) :
    unitInclusion.function point = point.val :=
  rfl

/-- The Beta law at each pair of shapes, on the unit interval. -/
noncomputable def unitKernel :
    Kernel Code.betaEnvironment.space (Syntax.FirstOrder.real .unitInterval).space :=
  (Analysis.Beta.kernel.precomp _ Code.parameters_measurable).comap unitInclusion

end RePPL.Distributions.Beta.Code

namespace RePPL.Distributions.Beta.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- Up to one, the conversion reads a positive real as itself. -/
theorem unitOf_eval {context : Ctx} (input : Env base context) (x : base.Refined .positive)
    (below : le x.val one) :
    ((Code.unitOf (.var .head)).eval base rfl (x, input)).val = x.val := by
  simp only [Code.unitOf, phrase_eval, Var.get, UnaryOp.eval]
  have inside : («Type».Domain.unitInterval).Holds x.val := ⟨le_of_lt x.property, below⟩
  rw [show base.classify .unitInterval x.val = .inr ⟨x.val, inside⟩ from
    RePPL.Ch.Carrier.Base.classify_of_holds inside]

theorem unitOf_measurable (input : Env base [.real .positive, .real .positive]) :
    MeasurableMap (FirstOrder.real .positive).space (FirstOrder.real .unitInterval).space
      (fun point => (Code.unitOf (.var .head)).eval base rfl (point, input)) :=
  MeasurableMap.comp
    (Measurable.Evidence.valueMeasurable
      (FirstOrderContext.cons (FirstOrder.real .positive) Code.betaEnvironment)
      (FirstOrder.real .unitInterval) (Code.unitOf (.var .head)) rfl)
    (Space.pair_measurable (MeasurableMap.identity _)
      (MeasurableMap.constant _ Code.betaEnvironment.space input))

/-- Certifies that the unit-interval Beta sampler `Code.beta` is semantically
well defined across all strictly positive shape parameters. -/
@[safe_rule] theorem beta_safe : Safe Code.beta Set.univ :=
  Safe.Meaning.bind_safe _ _ gammaRatio_safe
    (Safe.ret (Safe.of_pure (rfl : Pure (Code.unitOf (.var .head))) _))

/-- At shapes `first` and `second` the kernel is the Beta law on the unit
interval. -/
theorem beta_kernel_raw
    (b : Safe.FirstOrder.FirstOrderInterpretation Code.betaEnvironment (.real .unitInterval)
      Code.beta)
    (second first : base.Refined .positive) :
    b.kernel (second, (first, ())) =
      (Analysis.Beta.law first.val second.val).comap Code.unitInclusion := by
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (FirstOrder.real .positive)
    rfl b (Safe.FirstOrder.FirstOrderInterpretation.ret rfl) _ (unitOf_measurable _)).trans ?_
  rw [gammaRatio_kernel_raw]
  have full : (Analysis.Beta.law first.val second.val).comap Gamma.Code.inclusion
      (Set.complement fun x : base.Refined .positive => le x.val one) = ENNReal.zero := by
    have measurable : (FirstOrder.real .positive).space.Measurable
        (Set.complement fun x : base.Refined .positive => le x.val one) :=
      (Space.comap_measurable_iff _ _ _).mpr
        ⟨Set.complement (Iic one), borel.complement (measurable_iic one), rfl⟩
    rw [Measure.comap_apply _ _ measurable]
    apply ENNReal.le_antisymm _ (ENNReal.zero_le _)
    rw [← Analysis.Beta.law_ae_unit first.property second.property]
    exact (Analysis.Beta.law first.val second.val).mono
      fun value ⟨point, above, equal⟩ inside => by
      subst equal
      exact above inside.2
  have key := congrArg (fun law => Measure.comap law Code.unitInclusion)
    ((Measure.map_comp _ _ _ (unitOf_measurable (second, (first, ())))
        Code.unitInclusion.measurable).trans
      ((Measure.map_congr_on _ full _ Gamma.Code.inclusion.measurable fun value below =>
          unitOf_eval (context := [.real .positive, .real .positive]) (second, (first, ())) value
            below).trans
        (Analysis.Beta.law_comap_map first.property second.property)))
  simp only [Measure.comap_map] at key
  exact key

/-! ### Calls -/

section Call

variable {context : Ctx}

/-- A call's first-order kernel is the Beta law on the unit interval at the
call's shapes. -/
theorem beta_kernel {environment : FirstOrderContext context}
    {first second : context ⊢ ℝ>0} (firstPure : Pure first) (secondPure : Pure second)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment (.real .unitInterval)
      (Code.beta.subst (Gamma.Law.callSubstitution first second)))
    (input : Env base context) :
    meaning.kernel input =
      Code.unitKernel
        (second.eval base secondPure input, (first.eval base firstPure input, ())) := by
  let source : Safe.FirstOrder.FirstOrderInterpretation Code.betaEnvironment (.real .unitInterval)
      Code.beta := ⟨beta_safe⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply meaning source
      (Gamma.Law.callSubstitution_pure firstPure secondPure) (fun boundVar =>
        Safe.of_pure (Gamma.Law.callSubstitution_pure firstPure secondPure boundVar) Set.univ),
    Gamma.Law.callSubstitution_eval]
  exact beta_kernel_raw source _ _

end Call

end RePPL.Distributions.Beta.Law

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
