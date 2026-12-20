module
public import RePPL.Ch.Surface
public import RePPL.Ch.Surface.Draw
public import RePPL.Ch.Meaning.Measurable.ValueEvidence
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Categorical.Runtime.Law
public import RePPL.Ch.Meaning.Safe.FirstOrder
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Categorical.Runtime.Call

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Probability Probability.Measure Probability.Real

variable {context : Ctx}

abbrev callSubstitution (weights : context ⊢ Code.Weights) : Substitution [Code.Weights] context :=
  (Assignment.cons weights Assignment.nil).substitution

/-- `pick` at the weights `weights`. The surface writes it `categorical weights`,
as it writes the draw at static lanes `ℝ≥0^[n]`. -/
abbrev call (weights : context ⊢ Code.Weights) : Code context .prob .nat :=
  ch% Code.pick.subst (callSubstitution weights)

attribute [surface_draw categorical] call

theorem callSubstitution_pure {weights : context ⊢ Code.Weights} (pure : Pure weights) :
    ∀ {ty : Ty} (boundVar : Var [Code.Weights] ty), Pure (callSubstitution weights boundVar)
  | _, .head => pure

theorem weightsEnvironment : FirstOrderContext [Code.Weights] := ⟨.list (.real .nonneg), True.intro⟩

theorem ofAtomic_weights (weights : List NNReal) :
    Meaning.Space.Comparison.ofAtomic (FirstOrder.list (FirstOrder.real .nonneg))
        (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) weights) =
      Meaning.FirstOrder.List.encode (element := .real .nonneg) weights := by
  have read := (Meaning.FirstOrder.Values.related_iff_toAtomic (.list (.real .nonneg)) _ _).mp
    (Law.nnrealList_related weights)
  exact (congrArg (Meaning.Space.Comparison.ofAtomic (.list (.real .nonneg))) read).symm.trans
    (Meaning.Space.Comparison.ofAtomic_toAtomic _ _)

theorem enter_measurable :
    MeasurableMap (FirstOrder.list (FirstOrder.real .nonneg)).space weightsEnvironment.space
      (fun weights => (weights, ())) :=
  Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ())

open Meaning (Safe)

theorem call_safe {weights : context ⊢ Code.Weights} (weightsSafe : Safe weights Measure.Set.univ) :
    Safe (call weights) Measure.Set.univ :=
  Safe.subst Code.pick (callSubstitution weights) (fun
      | .head => weightsSafe) Law.pick_safe

theorem pick_kernel
    (meaning : Safe.FirstOrder.FirstOrderInterpretation weightsEnvironment .nat Code.pick)
    (input : Env base [Code.Weights]) :
    meaning.kernel input =
      Code.law (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) input.1) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq]
  refine (Law.pick_law _).trans ?_
  have carried :=
    ofAtomic_weights (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) input.1)
  rw [Surface.Derived.ListLaw.denoteEncode_decode] at carried
  change Code.law (Meaning.FirstOrder.List.decode
    (Meaning.Space.Comparison.ofAtomic (.list (.real .nonneg)) input.1)) = _
  erw [carried, Meaning.FirstOrder.List.decode_encode]

@[trust_claim] theorem call_kernel {environment : FirstOrderContext context}
    {weights : context ⊢ Code.Weights} (pure : Pure weights)
    (weightsSafe : Safe weights Measure.Set.univ)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment .nat (call weights))
    (input : Env base context) :
    meaning.kernel input =
      Code.law (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg)
        (weights.eval base pure input)) := by
  let source : Safe.FirstOrder.FirstOrderInterpretation weightsEnvironment .nat Code.pick :=
    ⟨Law.pick_safe⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply meaning source
      (callSubstitution_pure pure) (fun
        | .head => weightsSafe), pick_kernel]
  rfl

@[trust_claim] noncomputable def kernel :
    Kernel (FirstOrder.list (FirstOrder.real .nonneg)).space (Space.discrete Nat) :=
  (Safe.FirstOrder.FirstOrderInterpretation.kernel (⟨Law.pick_safe⟩ :
      Safe.FirstOrder.FirstOrderInterpretation weightsEnvironment .nat Code.pick)).precomp
    _ enter_measurable

@[trust_claim] theorem kernel_apply (weights : Code.Weights.denote base) :
    kernel weights =
      Code.law (Surface.Derived.ListLaw.denoteDecode base (.real .nonneg) weights) := by
  unfold kernel
  rw [Kernel.precomp_apply]
  exact pick_kernel _ (weights, ())

@[trust_claim] theorem kernel_apply_encode (weights : List NNReal) :
    kernel (Surface.Derived.ListLaw.denoteEncode base (.real .nonneg) weights) =
      Code.law weights := by
  rw [kernel_apply]
  erw [Surface.Derived.ListLaw.denoteDecode_encode]

@[trust_claim] theorem call_kernel_precomp {environment : FirstOrderContext context}
    {weights : context ⊢ Code.Weights}
    (evidence : ValueEvidence environment (.list (.real .nonneg)) weights)
    (weightsSafe : Safe weights Measure.Set.univ)
    (meaning : Safe.FirstOrder.FirstOrderInterpretation environment .nat (call weights)) :
    meaning.kernel = kernel.precomp _ evidence.measurable := by
  refine Kernel.ext fun input => ?_
  rw [call_kernel evidence.pure weightsSafe, Kernel.precomp_apply, kernel_apply]

/-- The draw at weights read everywhere is `law` at those weights, carried to
the natural numbers. -/
theorem call_law {weights : context ⊢ Code.Weights}
    (weightsSafe : Safe weights Measure.Set.univ) (callSafe : Safe (call weights) Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space .nat)
        (Meaning.Safe.Meaning.meaning (call weights) callSafe input)).val.map
        (Meaning.Space.Comparison.toAtomic FirstOrder.nat)
        (Meaning.FirstOrder.Values.toAtomic_measurable FirstOrder.nat) =
      Code.law (Meaning.FirstOrder.List.decode (element := .real .nonneg)
        (Meaning.Safe.Meaning.meaning weights weightsSafe input)) := by
  rw [Meaning.Safe.Meaning.subst_at Code.pick Law.pick_safe (callSubstitution weights)
    (fun | .head => weightsSafe) callSafe input
    (Meaning.Safe.Meaning.meaning weights weightsSafe input, ()) (fun | .head => rfl)]
  exact Law.pick_law _

end RePPL.Distributions.Categorical.Runtime.Call
