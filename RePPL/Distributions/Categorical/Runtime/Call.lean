import RePPL.Distributions.Categorical.Runtime.Law
import RePPL.Ch.Semantics.Build
import RePPL.Ag.Continuous.Registry
import Trust.Claim

/-! # Calls of the runtime categorical draw

A call `call weights` substitutes any pure list of weights into `pick`. Its
first-order kernel is `law` at the weights' value (`call_kernel`), read from
`pick_law` through the call substitution, so data reaches the law at runtime
and no theorem names a client program. `call_kernel_precomp` states it as
`kernel` precomposed with the weights.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Runtime

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable FirstOrderInterpretation)
open Problib Problib.Measure Problib.Real

variable {context : Ctx}

/-- The substitution a call `pick weights` elaborates to. -/
abbrev callSubstitution (weights : context ⊢ Weights) : Substitution [Weights] context :=
  Substitution.comp (Substitution.lift Surface.closedSubstitution) (Substitution.single weights)

/-- A draw of a position of `weights`. -/
abbrev call (weights : context ⊢ Weights) : Code context .prob .nat :=
  pick.subst (callSubstitution weights)

/-- Each entry of a call's substitution is pure where the weights are. -/
theorem callSubstitution_pure {weights : context ⊢ Weights} (pure : Pure weights) :
    ∀ {ty : Ty} (boundVar : Var [Weights] ty), Pure (callSubstitution weights boundVar)
  | _, .head => pure

/-- A call has a meaning wherever its weights do. -/
theorem call_interpretable {weights : context ⊢ Weights} (weightsI : Interpretable weights) :
    Interpretable (call weights) :=
  pick_interpretable'.subst _ fun
    | .head => weightsI

/-- The draw's own context, the weights alone. -/
theorem weightsEnvironment : FirstOrderContext [Weights] := ⟨.list .nnreal, True.intro⟩

/-- A list of weights carried to its quasi-Borel space is itself. -/
theorem ofAtomic_weights :
    ∀ weights : List NNReal, HigherOrder.ofAtomic (FirstOrder.list FirstOrder.nnreal) weights = weights
  | [] => rfl
  | weight :: rest => congrArg (weight :: ·) (ofAtomic_weights rest)

/-- The draw's first-order kernel, at the weights and the empty rest of its
context. -/
theorem pick_kernel (meaning : FirstOrderInterpretation weightsEnvironment .nat pick)
    (input : Env base [Weights]) :
    meaning.kernel input = law input.1 := by
  rw [FirstOrderInterpretation.kernel_apply, HigherOrder.lawMeasure_eq]
  refine (pick_law meaning.interpretable _).trans ?_
  exact congrArg law (ofAtomic_weights input.1)

/-- A call's first-order kernel is `law` at the weights' value. -/
@[trust_claim] theorem call_kernel {environment : FirstOrderContext context}
    {weights : context ⊢ Weights} (pure : Pure weights)
    (meaning : FirstOrderInterpretation environment .nat (call weights))
    (input : Env base context) :
    meaning.kernel input = law (weights.eval base pure input) := by
  let source : FirstOrderInterpretation weightsEnvironment .nat pick := ⟨pick_interpretable'⟩
  rw [FirstOrderInterpretation.kernel_subst_apply meaning source (callSubstitution_pure pure),
    pick_kernel]
  rfl

/-- The weights placed in the draw's context. -/
theorem enter_measurable :
    MeasurableMap (FirstOrder.list FirstOrder.nnreal).space weightsEnvironment.space
      (fun weights => (weights, ())) :=
  Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ())

/-- `law` as a kernel of the weights. -/
@[trust_claim] noncomputable def kernel :
    Kernel (FirstOrder.list FirstOrder.nnreal).space (Space.discrete Nat) :=
  (FirstOrderInterpretation.kernel
      (⟨pick_interpretable'⟩ : FirstOrderInterpretation weightsEnvironment .nat pick)).precomp
    _ enter_measurable

@[trust_claim] theorem kernel_apply (weights : List NNReal) : kernel weights = law weights := by
  unfold kernel
  rw [Kernel.precomp_apply]
  exact pick_kernel _ (weights, ())

/-- A call's first-order kernel is `kernel` precomposed with the weights. Its
`@[church]` registration keys a law at `call`, so `derive`'s replay keeps a
call's subprogram as a built kernel rather than unfolding `pick`. -/
@[church, trust_claim] theorem call_kernel_precomp {environment : FirstOrderContext context}
    {weights : context ⊢ Weights}
    (evidence : ValueEvidence environment (.list .nnreal) weights)
    (meaning : FirstOrderInterpretation environment .nat (call weights)) :
    meaning.kernel = kernel.precomp _ evidence.measurable := by
  refine Kernel.ext fun input => ?_
  rw [call_kernel evidence.pure, Kernel.precomp_apply, kernel_apply]

end RePPL.Distributions.Categorical.Runtime
